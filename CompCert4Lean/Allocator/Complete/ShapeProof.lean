import CompCert4Lean.Allocator.Complete.ShapeKeys
import CompCert4Lean.Allocator.Complete.CallPremises
import CompCert4Lean.Allocator.Complete.CallSitesProof
import CompCert4Lean.Allocator.Complete.TailTargetsProof
import CompCert4Lean.Allocator.Complete.ParMoves
import CompCert4Lean.Allocator.Complete.EntryObligation
import CompCert4Lean.Allocator.Complete.SlotBuild
import CompCert4Lean.Allocator.Complete.EntryBlockProof
import CompCert4Lean.Allocator.Complete.ClassRespect
import CompCert4Lean.Allocator.Complete.MoveStep

/-!
# The per-shape budget fields from key traces (completeness plan §5.7)

From `MoveStepFacts` (emission) and `ShapeKeys` (allocator), the validator's block transfer
succeeds on the annotation of every nop, operation, load, store, condition, jump table and
return block and lands below the start annotation (`TransferOK`), so the corresponding
`BudgetObligation` fields hold (`ShapeObligations.shapeObligation_of_transfer`).

The proof follows the equations backwards through the block. Below the key map after each XTL
instruction, the validator's step for that instruction succeeds and lands below the key map
before it: moves by `MoveStepFacts`; the use/def step of an operation or load, the argument
equations and the clobber checks by the key conditions (`LocalKeys`) and the coloring's
conflicts (`TraceConflicts.trace_conflicts`, `trace_killed`).
-/

namespace CompCert4Lean.Allocator.Complete.ShapeProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete.BudgetAnnotation CompCert4Lean.Allocator.Complete.AnnotationEdges
open CompCert4Lean.Allocator.Complete.ShapeKeys CompCert4Lean.Allocator.Complete.LivenessSound
open CompCert4Lean.Allocator.Complete.CallPremises (Trail)
open CompCert4Lean.Allocator.Complete.EntryPremises (EmitsAll)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-! ## Bounds at the block boundaries -/

theorem below_of_equationsOf {t : Trace} {origin : Array (List Nat)} {H : Holds} {live : IndexSet}
    {w : String} {e : eqs} (h : equationsOf t origin H live w = .ok e) {K : Nat → List Nat}
    (hk : ∀ x ∈ live, ∀ k ∈ holdsOf origin H x, k ∈ K x) : Below t K live e := by
  intro q hq
  obtain ⟨x, hx, l, hl, key, hkey, rfl⟩ := (equationsOf_spec t origin H live w e h q).1 hq
  exact ⟨x, hx, l, hl, key, hk x hx key hkey, rfl⟩

theorem le_of_below {t : Trace} {origin : Array (List Nat)} {H : Holds} {live : IndexSet}
    {w : String} {e' : eqs} (h : equationsOf t origin H live w = .ok e') {K : Nat → List Nat}
    {L : IndexSet} (hL : Sub L live) (hk : ∀ x ∈ L, ∀ k ∈ K x, k ∈ holdsOf origin H x) {e : eqs}
    (hb : Below t K L e) : EqsLe e e' := by
  intro q hq
  obtain ⟨x, hx, l, hl, key, hkey, rfl⟩ := hb q hq
  exact (equationsOf_spec t origin H live w e' h _).2 ⟨x, hL x hx, l, hl, key, hk x hx key hkey, rfl⟩

theorem below_mono {t : Trace} {K K' : Nat → List Nat} {L L' : IndexSet} {e : eqs}
    (hb : Below t K' L' e) (hL : ∀ z ∈ L', ∀ l, t.coloring.locations[z]? = some l →
      ∀ k ∈ K' z, z ∈ L ∧ k ∈ K z) : Below t K L e := by
  intro q hq
  obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := hb q hq
  obtain ⟨h1, h2⟩ := hL z hz l hl key hkey
  exact ⟨z, h1, l, hl, key, h2, rfl⟩

theorem below_empty (t : Trace) (K : Nat → List Nat) (L : IndexSet) : Below t K L empty_eqs :=
  fun q hq => False.elim (EqSet.empty_1 q hq)

/-! ## The validator's primitives on a bound -/

theorem reg_unconstrained_ok (r : reg) (e : eqs) (h : ∀ q, EqSet.In q e.eqs1 → q.ereg ≠ r) :
    reg_unconstrained r e = true := by
  unfold reg_unconstrained
  cases hm : EqSet.mem_between (select_reg_l r) (select_reg_h r) e.eqs1
  · rfl
  · obtain ⟨q, hq, hl, hh⟩ := Lib.FSetAVLplus.Make.mem_between_1 _ _ _ _ hm
    exact absurd ((Allocproof.select_reg_charact r q).1 ⟨hl, hh⟩) (h q hq)

theorem can_undef_ok (e : eqs) : ∀ ml : List mreg,
    (∀ m ∈ ml, ∀ q, EqSet.In q e.eqs1 → Loc.diff (.R m) q.eloc) → can_undef ml e = true
  | [], _ => rfl
  | m :: ms, h => by
      simp only [can_undef, Bool.and_eq_true]
      exact ⟨ParMoves.loc_unconstrained_ok _ e (h m List.mem_cons_self),
        can_undef_ok e ms fun m' hm' => h m' (List.mem_cons_of_mem _ hm')⟩

/-- `add_equations` succeeds on equal lengths and adds one equation per pair. -/
theorem add_equations_spec : ∀ (rs : List reg) (ms : List mreg) (e : eqs), rs.length = ms.length →
    ∃ e', add_equations rs ms e = some e' ∧ ∀ q, EqSet.In q e'.eqs1 →
      EqSet.In q e.eqs1 ∨ ∃ j, ∃ (h1 : j < rs.length) (h2 : j < ms.length),
        q = { ekind := .Full, ereg := rs[j], eloc := .R ms[j] }
  | [], [], e, _ => ⟨e, rfl, fun q hq => .inl hq⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | r :: rs, m :: ms, e, h => by
      obtain ⟨e', he', hq⟩ := add_equations_spec rs ms
        (add_equation { ekind := .Full, ereg := r, eloc := .R m } e) (by simpa using h)
      refine ⟨e', he', fun q hq' => ?_⟩
      rcases hq q hq' with hq1 | ⟨j, h1, h2, rfl⟩
      · rcases (mem_add_equation _ q e).1 hq1 with rfl | hq1
        · exact .inr ⟨0, by simp, by simp, rfl⟩
        · exact .inl hq1
      · exact .inr ⟨j + 1, by simp [h1], by simp [h2], rfl⟩

theorem locOf_some {c : Coloring} {z : Nat} {l : loc} (h : c.locations[z]? = some l) :
    ColoringSound.locOf c z = l := by
  simp [ColoringSound.locOf, h]

theorem eqOf_regKey (r : reg) (l : loc) : eqOf (regKey r) l = { ekind := .Full, ereg := r, eloc := l } := by
  simp only [eqOf, regKey]; exact congrArg (fun x => ({ ekind := .Full, ereg := x, eloc := l } : equation)) (PArith.Pnat.Pos2Nat.id (r : positive))

/-- The argument equations of an instruction are below the key map before it. -/
theorem add_args_below {t : Trace} {K : Nat → List Nat} {L : IndexSet} {args : List reg}
    {xargs : List Nat} {args' : List mreg} (hk : ArgKeys args xargs K L)
    (hlen : args'.length = xargs.length)
    (hloc : ∀ j (h1 : j < xargs.length) (h2 : j < args'.length),
      t.coloring.locations[xargs[j]]? = some (.R args'[j]))
    {e e' : eqs} (hb : ∀ q, EqSet.In q e.eqs1 → InB t K L q)
    (he' : ∀ q, EqSet.In q e'.eqs1 →
      EqSet.In q e.eqs1 ∨ ∃ j, ∃ (h1 : j < args.length) (h2 : j < args'.length),
        q = { ekind := .Full, ereg := args[j], eloc := .R args'[j] }) :
    Below t K L e' := by
  intro q hq
  rcases he' q hq with hq | ⟨j, h1, h2, rfl⟩
  · exact hb q hq
  · have hj : j < xargs.length := hk.1 ▸ h1
    obtain ⟨hmem, hkey⟩ := hk.2 j hj h1
    exact ⟨xargs[j], hmem, _, hloc j hj h2, _, hkey, (eqOf_regKey _ _).symm⟩

/-- **The use/def step** of an operation or load defining `res` in `d` (located at `res'`):
below the key map after the instruction, `transfer_use_def` succeeds and lands below the key map
before it. -/
theorem useDef_step {t : Trace} {K K' : Nat → List Nat} {L' L : IndexSet} {args : List reg}
    {res : reg} {xargs : List Nat} {d : Nat} {ms : List mreg} {args' : List mreg} {res' : mreg}
    (hk : DefKeys args res xargs d ms K K' L' L)
    (hd : t.coloring.locations[d]? = some (.R res'))
    (hconf : ∀ y ∈ L', d ≠ y → Loc.diff (ColoringSound.locOf t.coloring d)
      (ColoringSound.locOf t.coloring y))
    (hkill : ∀ m ∈ ms, ∀ y ∈ L', y ≠ d → machineIndex m ≠ y →
      Loc.diff (.R m) (ColoringSound.locOf t.coloring y))
    (hlive : ∀ z ∈ L', z ≠ d → z ∈ L)
    (hlen : args'.length = xargs.length)
    (hloc : ∀ j (h1 : j < xargs.length) (h2 : j < args'.length),
      t.coloring.locations[xargs[j]]? = some (.R args'[j]))
    {e : eqs} (hb : Below t K' L' e) :
    ∃ e', transfer_use_def args res args' res' ms e = some e' ∧ Below t K L e' := by
  obtain ⟨hdk, hother, hargs, hkilled⟩ := hk
  let qd : equation := { ekind := .Full, ereg := res, eloc := .R res' }
  -- every remaining equation belongs to a variable other than `d`
  have hrest : ∀ q, EqSet.In q (remove_equation qd e).eqs1 → ∃ z ∈ L', z ≠ d ∧ ∃ l,
      t.coloring.locations[z]? = some l ∧ ∃ key ∈ K' z, q = eqOf key l := by
    intro q hq
    obtain ⟨hne, hq⟩ := (mem_remove_equation qd q e).1 hq
    obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := hb q hq
    by_cases hzd : z = d
    · subst hzd
      rw [hd] at hl; cases hl
      exact absurd (by simp only [eqOf, hdk key hkey, qd]) hne
    · exact ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩
  have hcheck : (reg_loc_unconstrained res (.R res') (remove_equation qd e) &&
      can_undef ms (remove_equation qd e)) = true := by
    simp only [reg_loc_unconstrained, Bool.and_eq_true]
    refine ⟨⟨reg_unconstrained_ok _ _ fun q hq => ?_, ParMoves.loc_unconstrained_ok _ _ fun q hq => ?_⟩,
      can_undef_ok _ _ fun m hm q hq => ?_⟩
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      exact (hother z hz hzd key hkey).1
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      have := hconf z hz (Ne.symm hzd)
      rwa [locOf_some hd, locOf_some hl] at this
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      by_cases hmz : machineIndex m = z
      · subst hmz
        rw [hkilled m hm hz (by simpa using hzd)] at hkey
        cases hkey
      · have := hkill m hm z hz hzd hmz
        rwa [locOf_some hl] at this
  obtain ⟨e', he', hspec⟩ := add_equations_spec args args' (remove_equation qd e)
    (by rw [hlen, hargs.1])
  refine ⟨e', ?_, add_args_below hargs hlen hloc (fun q hq => ?_) hspec⟩
  · simp only [transfer_use_def]
    rw [if_pos hcheck]
    exact he'
  · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
    exact ⟨z, hlive z hz hzd, l, hl, key, (hother z hz hzd key hkey).2, rfl⟩

theorem below_pass {t : Trace} {K K' : Nat → List Nat} {L' L : IndexSet} (hp : Pass K K' L')
    (hlive : ∀ z ∈ L', z ∈ L) {e : eqs} (hb : Below t K' L' e) : Below t K L e :=
  below_mono hb fun z hz _ _ k hk => ⟨hlive z hz, hp z hz k hk⟩

/-- Nothing in a bound sits in a register the instruction destroys. -/
theorem can_undef_below {t : Trace} {K' : Nat → List Nat} {L' : IndexSet} {ms : List mreg}
    (hkilled : Killed ms none K' L')
    (hkill : ∀ m ∈ ms, ∀ y ∈ L', machineIndex m ≠ y →
      Loc.diff (.R m) (ColoringSound.locOf t.coloring y))
    {e : eqs} (hb : Below t K' L' e) : can_undef ms e = true := by
  refine can_undef_ok _ _ fun m hm q hq => ?_
  obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := hb q hq
  by_cases hmz : machineIndex m = z
  · subst hmz
    rw [hkilled m hm hz (by simp)] at hkey
    cases hkey
  · have := hkill m hm z hz hmz
    rwa [locOf_some hl] at this

/-- **Argument equations** of a store, condition or jump table: below the key map after the
instruction, the clobber check passes and `add_equations` lands below the key map before it. -/
theorem args_step {t : Trace} {K K' : Nat → List Nat} {L' L : IndexSet} {args : List reg}
    {xargs : List Nat} {ms : List mreg} {args' : List mreg} (hp : Pass K K' L')
    (hlive : ∀ z ∈ L', z ∈ L) (hk : ArgKeys args xargs K L) (hkilled : Killed ms none K' L')
    (hkill : ∀ m ∈ ms, ∀ y ∈ L', machineIndex m ≠ y →
      Loc.diff (.R m) (ColoringSound.locOf t.coloring y))
    (hlen : args'.length = xargs.length)
    (hloc : ∀ j (h1 : j < xargs.length) (h2 : j < args'.length),
      t.coloring.locations[xargs[j]]? = some (.R args'[j]))
    {e : eqs} (hb : Below t K' L' e) :
    can_undef ms e = true ∧ ∃ e', add_equations args args' e = some e' ∧ Below t K L e' := by
  refine ⟨can_undef_below hkilled hkill hb, ?_⟩
  obtain ⟨e', he', hspec⟩ := add_equations_spec args args' e (by rw [hlen, hk.1])
  exact ⟨e', he', add_args_below hk hlen hloc (fun q hq => below_pass hp hlive hb q hq) hspec⟩

theorem allocatedRegister_loc' {c : Coloring} {d : Nat} {r : mreg}
    (h : allocatedRegister c d = .ok r) : c.locations[d]? = some (.R r) := by
  unfold allocatedRegister allocatedLocation at h
  cases hl : c.locations[d]? with
  | none => simp [hl, bind, Except.bind] at h
  | some l =>
    simp only [hl, bind, Except.bind] at h
    cases l with
    | R r' => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
    | S => cases h

/-- The convention argument equations of a call are below the key map before it. -/
theorem conv_args_aux {t : Trace} {K : Nat → List Nat} {L : IndexSet} :
    ∀ (args : List reg) (tys : List typ) (ls : List (rpair loc)) (locs : List Nat) (e : eqs),
      locs.length = args.length → ls.length = locs.length → tys.length = locs.length →
      (∀ j (h1 : j < locs.length) (h2 : j < ls.length), ∃ l, ls[j] = .One l ∧
        t.coloring.locations[locs[j]]? = some l) →
      (∀ j (h1 : j < locs.length) (h2 : j < args.length), locs[j] ∈ L ∧ regKey args[j] ∈ K locs[j]) →
      Below t K L e → ∃ e', add_equations_args args tys ls e = some e' ∧ Below t K L e'
  | [], [], [], [], e, _, _, _, _, _, hb => ⟨e, rfl, hb⟩
  | r :: args, ty :: tys, l0 :: ls, x :: locs, e, h1, h2, h3, hl, hk, hb => by
      obtain ⟨l, hl0, hxl⟩ := hl 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hl0 hxl
      subst hl0
      obtain ⟨hxL, hxk⟩ := hk 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hxL hxk
      have hb' : Below t K L (add_equation { ekind := .Full, ereg := r, eloc := l } e) := by
        intro q hq
        rcases (mem_add_equation _ q e).1 hq with rfl | hq
        · exact ⟨x, hxL, l, hxl, _, hxk, (eqOf_regKey _ _).symm⟩
        · exact hb q hq
      exact conv_args_aux args tys ls locs _ (by simpa using h1) (by simpa using h2)
        (by simpa using h3)
        (fun j a b => by
          have := hl (j + 1) (by simpa using a) (by simpa using b)
          simp only [List.getElem_cons_succ] at this
          exact this)
        (fun j a b => by
          have := hk (j + 1) (by simpa using a) (by simpa using b)
          simp only [List.getElem_cons_succ] at this
          exact this) hb'
  | [], _ :: _, _, _, _, h1, h2, h3, _, _, _ => by simp_all
  | [], [], _ :: _, _, _, h1, h2, h3, _, _, _ => by simp_all
  | [], [], [], _ :: _, _, h1, h2, h3, _, _, _ => by simp_all
  | _ :: _, [], _, _, _, h1, h2, h3, _, _, _ => by simp_all
  | _ :: _, _ :: _, [], _, _, h1, h2, h3, _, _, _ => by simp_all
  | _ :: _, _ :: _, _ :: _, [], _, h1, h2, h3, _, _, _ => by simp_all

theorem conv_args_step {cfg : CompilerConfig} {t : Trace} {K : Nat → List Nat} {L : IndexSet}
    {sg : signature} {args : List reg} {locs : List Nat} (hk : ArgKeys args locs K L)
    (hl : CallPremises.ArgLocs cfg t sg locs) {e : eqs} (hb : Below t K L e) :
    ∃ e', add_equations_args args (proj_sig_args sg) (X86.Conventions1.loc_arguments cfg sg) e =
      some e' ∧ Below t K L e' :=
  conv_args_aux _ _ _ locs e hk.1 hl.1.symm hl.2.1 (fun j h1 h2 => hl.2.2 j h1 h2)
    (fun j h1 h2 => hk.2 j h1 h2) hb

/-- The target equation of a call is below the key map before it. -/
theorem ros_step {t : Trace} {K : Nat → List Nat} {L : IndexSet} {ros : Sum reg ident}
    {tgt : Sum Nat ident} {ros' : Sum mreg ident} (hk : CallPremises.TargetKeys ros tgt K L)
    (he : allocatedTarget t.coloring tgt = .ok ros') {e : eqs} (hb : Below t K L e) :
    ∃ e', add_equation_ros ros ros' e = some e' ∧ Below t K L e' := by
  cases ros <;> cases tgt <;> simp only [CallPremises.TargetKeys] at hk
  · rename_i r v
    simp only [allocatedTarget, bind, Except.bind, pure, Except.pure] at he
    split at he
    · cases he
    rename_i r' hr'
    cases he
    refine ⟨_, rfl, fun q hq => ?_⟩
    rcases (mem_add_equation _ q e).1 hq with rfl | hq
    · exact ⟨v, hk.1, _, allocatedRegister_loc' hr', _, hk.2, (eqOf_regKey _ _).symm⟩
    · exact hb q hq
  · rename_i id v
    subst hk
    simp only [allocatedTarget, pure, Except.pure] at he
    cases he
    obtain ⟨_, hid⟩ := ShapeMatching.sumbool_refl (ident_eq id id) rfl
    exact ⟨e, by simp only [add_equation_ros, hid]; rfl, hb⟩

theorem no_caller_saves_ok (cfg : CompilerConfig) (e : eqs)
    (h : ∀ q, EqSet.In q e.eqs1 → (match q.eloc with
      | .R r => X86.Conventions1.is_callee_save cfg r
      | .S .Outgoing _ _ => false
      | .S _ _ _ => true) = true) : no_caller_saves cfg e = true := by
  unfold no_caller_saves
  have hc : ∀ (f : EqSet.elt → Bool),
      Lib.FSetInterface.compat_bool EqSet.E.eq f := fun f x y (h : x = y) => h ▸ rfl
  exact EqSet.for_all_1 _ _ (hc _) h

theorem callee_save_of_not_destroyed {cfg : CompilerConfig} {r : mreg}
    (h : r ∉ X86.Conventions1.destroyed_at_call cfg) : X86.Conventions1.is_callee_save cfg r = true := by
  simp only [X86.Conventions1.destroyed_at_call, List.mem_filter, not_and, Bool.not_eq_true',
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  have := h (X86.Machregs.all_mregs_complete r)
  cases hc : X86.Conventions1.is_callee_save cfg r <;> simp_all

/-- **The result step of a call** returning `res` in `r` (located at `R m`): below the key map
after the call, the result equation is removed, the result and clobber checks pass, and the rest
is below the key map before the call. -/
theorem call_step {cfg : CompilerConfig} {t : Trace} {K K' : Nat → List Nat} {L' L : IndexSet}
    {args : List reg} {res : reg} {locs : List Nat} {r : Nat} {m : mreg}
    (hk : DefKeys args res locs r (X86.Conventions1.destroyed_at_call cfg) K K' L' L)
    (hout : CallPremises.OutgoingDead t K' L' r)
    (hd : t.coloring.locations[r]? = some (.R m)) (hr : r = machineIndex m)
    (hm : m ∈ X86.Conventions1.destroyed_at_call cfg)
    (hkill : ∀ m' ∈ X86.Conventions1.destroyed_at_call cfg, ∀ y ∈ L', y ≠ r →
      machineIndex m' ≠ y → Loc.diff (.R m') (ColoringSound.locOf t.coloring y))
    (hlive : ∀ z ∈ L', z ≠ r → z ∈ L) {e : eqs} (hb : Below t K' L' e) :
    ∃ e', remove_equations_res res (.One m) e = some e' ∧
      callResultGuard cfg res (.One m) e' = true ∧ Below t K L e' := by
  obtain ⟨hdk, hother, -, hkilled⟩ := hk
  let qd : equation := { ekind := .Full, ereg := res, eloc := .R m }
  have hrest : ∀ q, EqSet.In q (remove_equation qd e).eqs1 → ∃ z ∈ L', z ≠ r ∧ ∃ l,
      t.coloring.locations[z]? = some l ∧ ∃ key ∈ K' z, q = eqOf key l := by
    intro q hq
    obtain ⟨hne, hq⟩ := (mem_remove_equation qd q e).1 hq
    obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := hb q hq
    by_cases hzd : z = r
    · subst hzd
      rw [hd] at hl; cases hl
      exact absurd (by simp only [eqOf, hdk key hkey, qd]) hne
    · exact ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩
  refine ⟨_, rfl, ?_, fun q hq => ?_⟩
  · simp only [callResultGuard, regs_of_rpair, List.all_cons, List.all_nil, Bool.and_true,
      reg_loc_unconstrained, Bool.and_eq_true]
    refine ⟨⟨reg_unconstrained_ok _ _ fun q hq => ?_, ParMoves.loc_unconstrained_ok _ _ fun q hq => ?_⟩,
      no_caller_saves_ok _ _ fun q hq => ?_⟩
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      exact (hother z hz hzd key hkey).1
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      have := hkill m hm z hz hzd (by rw [← hr]; exact Ne.symm hzd)
      rwa [locOf_some hl] at this
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      simp only [eqOf]
      cases l with
      | R r0 =>
          apply callee_save_of_not_destroyed
          intro hr0
          by_cases hz0 : machineIndex r0 = z
          · subst hz0
            rw [hkilled r0 hr0 hz (by simpa using hzd)] at hkey
            cases hkey
          · have := hkill r0 hr0 z hz hzd hz0
            rw [locOf_some hl] at this
            exact this rfl
      | S sl ofs ty =>
          cases sl with
          | Outgoing =>
              rw [hout z hz hzd ofs ty hl] at hkey
              cases hkey
          | Local => rfl
          | Incoming => rfl
  · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
    exact ⟨z, hlive z hz hzd, l, hl, key, (hother z hz hzd key hkey).2, rfl⟩

/-! ## Builtin operands -/

theorem chunk_refl (c : memory_chunk) : ∃ h, chunk_eq c c = .left h :=
  ShapeMatching.sumbool_refl _ rfl

theorem ident_refl (id : ident) : ∃ h, ident_eq id id = .left h :=
  ShapeMatching.sumbool_refl _ rfl

/-- A matched builtin operand adds equations below the key map. -/
theorem barg_step {env : regenv} {t : Trace} {K : Nat → List Nat} {L : IndexSet} :
    ∀ {a : builtin_arg reg} {x : builtin_arg Nat}, CallPremises.ArgMatch K L a x →
      ∀ {x' : builtin_arg loc}, allocatedBuiltinArg t.coloring x = .ok x' →
      ∀ {e : eqs}, Below t K L e →
        ∃ e', add_equations_builtin_arg env a x' e = some e' ∧ Below t K L e'
  | _, _, .ba (r := r) (v := v) hv hk, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, bind, Except.bind] at hx
      cases hl : t.coloring.locations[v]? with
      | none => simp [allocatedLocation, hl] at hx
      | some l =>
        simp only [allocatedLocation, hl, pure, Except.pure, Except.ok.injEq] at hx
        subst hx
        refine ⟨_, rfl, fun q hq => ?_⟩
        rcases (mem_add_equation _ q e).1 hq with rfl | hq
        · exact ⟨v, hv, l, hl, _, hk, (eqOf_regKey _ _).symm⟩
        · exact hb q hq
  | _, _, .int n, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      exact ⟨e, by simp [add_equations_builtin_arg, Lib.Integers.Int.eq_true_proof n], hb⟩
  | _, _, .long n, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      exact ⟨e, by simp [add_equations_builtin_arg, Lib.Integers.Int64.eq_true_proof n], hb⟩
  | _, _, .float x, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      obtain ⟨_, h⟩ := ShapeMatching.sumbool_refl (Lib.Floats.Float.eq_dec x x) rfl
      exact ⟨e, by simp only [add_equations_builtin_arg, h]; rfl, hb⟩
  | _, _, .single x, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      obtain ⟨_, h⟩ := ShapeMatching.sumbool_refl (Lib.Floats.Float32.eq_dec x x) rfl
      exact ⟨e, by simp only [add_equations_builtin_arg, h]; rfl, hb⟩
  | _, _, .loadstack c o, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      obtain ⟨_, h⟩ := chunk_refl c
      exact ⟨e, by simp only [add_equations_builtin_arg, h, Lib.Integers.Ptrofs.eq_true_proof o]; rfl, hb⟩
  | _, _, .addrstack o, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      exact ⟨e, by simp [add_equations_builtin_arg, Lib.Integers.Ptrofs.eq_true_proof o], hb⟩
  | _, _, .loadglobal c id o, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      obtain ⟨_, h⟩ := chunk_refl c
      obtain ⟨_, h2⟩ := ident_refl id
      exact ⟨e, by simp only [add_equations_builtin_arg, h, h2, Lib.Integers.Ptrofs.eq_true_proof o]; rfl, hb⟩
  | _, _, .addrglobal id o, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at hx; subst hx
      obtain ⟨_, h2⟩ := ident_refl id
      exact ⟨e, by simp only [add_equations_builtin_arg, h2, Lib.Integers.Ptrofs.eq_true_proof o]; rfl, hb⟩
  | _, _, .splitlong h1 h2, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, bind, Except.bind] at hx
      split at hx
      · cases hx
      rename_i a1 ha1
      split at hx
      · cases hx
      rename_i a2 ha2
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      obtain ⟨e1, he1, hb1⟩ := barg_step (env := env) h1 ha1 hb
      obtain ⟨e2, he2, hb2⟩ := barg_step (env := env) h2 ha2 hb1
      exact ⟨e2, by simp only [add_equations_builtin_arg, he1, he2], hb2⟩
  | _, _, .addptr h1 h2, x', hx, e, hb => by
      simp only [allocatedBuiltinArg, bind, Except.bind] at hx
      split at hx
      · cases hx
      rename_i a1 ha1
      split at hx
      · cases hx
      rename_i a2 ha2
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      obtain ⟨e1, he1, hb1⟩ := barg_step (env := env) h1 ha1 hb
      obtain ⟨e2, he2, hb2⟩ := barg_step (env := env) h2 ha2 hb1
      exact ⟨e2, by simp only [add_equations_builtin_arg, he1, he2], hb2⟩

theorem mapM_barg_cons {c : Coloring} {x : builtin_arg Nat} {xs : List (builtin_arg Nat)}
    {ys : List (builtin_arg loc)} (h : (x :: xs).mapM (allocatedBuiltinArg c) = .ok ys) :
    ∃ y ys', ys = y :: ys' ∧ allocatedBuiltinArg c x = .ok y ∧
      xs.mapM (allocatedBuiltinArg c) = .ok ys' := by
  simp only [List.mapM_cons, bind, Except.bind] at h
  split at h
  · cases h
  rename_i y hy
  split at h
  · cases h
  rename_i ys' hys
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact ⟨y, ys', h.symm, hy, hys⟩

theorem mapM_barg_nil {c : Coloring} {ys : List (builtin_arg loc)}
    (h : ([] : List (builtin_arg Nat)).mapM (allocatedBuiltinArg c) = .ok ys) : ys = [] := by
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

theorem bargs_step {env : regenv} {t : Trace} {K : Nat → List Nat} {L : IndexSet} :
    ∀ {args : List (builtin_arg reg)} {xs : List (builtin_arg Nat)},
      CallPremises.ArgsMatch K L args xs →
      ∀ {ys : List (builtin_arg loc)}, xs.mapM (allocatedBuiltinArg t.coloring) = .ok ys →
      ∀ {e : eqs}, Below t K L e →
        ∃ e', add_equations_builtin_args env args ys e = some e' ∧ Below t K L e'
  | _, _, .nil, ys, hy, e, hb => by
      rw [mapM_barg_nil hy]; exact ⟨e, rfl, hb⟩
  | _, _, .cons ha hr, ys, hy, e, hb => by
      obtain ⟨y, ys', rfl, hy1, hys⟩ := mapM_barg_cons hy
      obtain ⟨e1, he1, hb1⟩ := barg_step (env := env) ha hy1 hb
      obtain ⟨e2, he2, hb2⟩ := bargs_step (env := env) hr hys hb1
      exact ⟨e2, by simp only [add_equations_builtin_args, he1, he2], hb2⟩

theorem barg_shape {c : Coloring} {x : builtin_arg Nat} {x' : builtin_arg loc}
    (h : allocatedBuiltinArg c x = .ok x') :
    match x, x' with
    | .BA _, .BA _ => True
    | .BA_int n, .BA_int n' => n = n'
    | .BA_long n, .BA_long n' => n = n'
    | .BA_float n, .BA_float n' => n = n'
    | .BA_single n, .BA_single n' => n = n'
    | .BA_loadstack c o, .BA_loadstack c' o' => c = c' ∧ o = o'
    | .BA_addrstack o, .BA_addrstack o' => o = o'
    | .BA_loadglobal c id o, .BA_loadglobal c' id' o' => c = c' ∧ id = id' ∧ o = o'
    | .BA_addrglobal id o, .BA_addrglobal id' o' => id = id' ∧ o = o'
    | .BA_splitlong hi lo, .BA_splitlong hi' lo' =>
        allocatedBuiltinArg c hi = .ok hi' ∧ allocatedBuiltinArg c lo = .ok lo'
    | .BA_addptr a b, .BA_addptr a' b' =>
        allocatedBuiltinArg c a = .ok a' ∧ allocatedBuiltinArg c b = .ok b'
    | _, _ => False := by
  cases x <;> simp only [allocatedBuiltinArg, bind, Except.bind, pure, Except.pure] at h
  · split at h
    · cases h
    · cases h; trivial
  all_goals first
    | (cases h; simp)
    | (split at h
       · cases h
       rename_i a1 ha1
       split at h
       · cases h
       rename_i a2 ha2
       cases h
       exact ⟨ha1, ha2⟩)

/-- An RTL operand that does not fit an XTL operand's shape does not fit its emitted operand. -/
theorem fits_false {env : regenv} {c : Coloring} :
    ∀ (x : builtin_arg Nat) (a : builtin_arg reg) (x' : builtin_arg loc) (e : eqs),
      CallPremises.shapeFits env a x = false → allocatedBuiltinArg c x = .ok x' →
      add_equations_builtin_arg env a x' e = none
  | x, a, x', e, hf, hx => by
      induction x generalizing a x' e with
      | BA_splitlong hi lo ih1 ih2 =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs
          obtain ⟨h1, h2⟩ := hs
          cases a with
          | BA r =>
              rename_i hi' lo'
              have s1 := barg_shape h1
              have s2 := barg_shape h2
              cases hi <;> cases hi' <;> simp only at s1 <;> cases lo <;> cases lo' <;>
                simp only at s2 <;> simp only [add_equations_builtin_arg] <;>
                simp only [CallPremises.shapeFits] at hf <;> simp [hf]
          | BA_splitlong ha la =>
              simp only [CallPremises.shapeFits, Bool.and_eq_false_iff] at hf
              simp only [add_equations_builtin_arg]
              rcases hf with hf | hf
              · rw [ih1 ha _ e hf h1]
              · cases hq : add_equations_builtin_arg env ha _ e with
                | none => rfl
                | some e1 => exact ih2 la _ e1 hf h2
          | _ => simp [add_equations_builtin_arg]
      | BA_addptr a1 a2 ih1 ih2 =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs
          obtain ⟨h1, h2⟩ := hs
          cases a with
          | BA_addptr ha la =>
              simp only [CallPremises.shapeFits, Bool.and_eq_false_iff] at hf
              simp only [add_equations_builtin_arg]
              rcases hf with hf | hf
              · rw [ih1 ha _ e hf h1]
              · cases hq : add_equations_builtin_arg env ha _ e with
                | none => rfl
                | some e1 => exact ih2 la _ e1 hf h2
          | _ => simp [add_equations_builtin_arg]
      | BA_float f =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs
          subst hs
          cases a with
          | BA_float g =>
              simp only [add_equations_builtin_arg]
              split
              · rename_i h
                simp only [CallPremises.shapeFits] at hf
                revert h hf
                cases Lib.Floats.Float.eq_dec g f <;> intro hf h
                · cases hf
                · cases h
              · rfl
          | _ => simp [add_equations_builtin_arg]
      | BA_single f =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs
          subst hs
          cases a with
          | BA_single g =>
              simp only [add_equations_builtin_arg]
              split
              · rename_i h
                simp only [CallPremises.shapeFits] at hf
                revert h hf
                cases Lib.Floats.Float32.eq_dec g f <;> intro hf h
                · cases hf
                · cases h
              · rfl
          | _ => simp [add_equations_builtin_arg]
      | BA_loadstack c o =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs
          obtain ⟨rfl, rfl⟩ := hs
          cases a with
          | BA_loadstack c' o' =>
              simp only [add_equations_builtin_arg]
              split
              · rename_i h
                simp only [CallPremises.shapeFits] at hf
                revert h hf
                cases chunk_eq c' c <;> intro hf h
                · exact absurd ((show Lib.Integers.Ptrofs.eq o' o = true from h).symm.trans
                    (show Lib.Integers.Ptrofs.eq o' o = false from hf)) (by simp)
                · cases h
              · rfl
          | _ => simp [add_equations_builtin_arg]
      | BA_loadglobal c id o =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          cases a with
          | BA_loadglobal c' id' o' =>
              simp only [add_equations_builtin_arg]
              split
              · rename_i h
                simp only [CallPremises.shapeFits] at hf
                revert h hf
                cases chunk_eq c' c <;> cases ident_eq id' id <;> intro hf h
                · exact absurd ((show Lib.Integers.Ptrofs.eq o' o = true from h).symm.trans
                    (show Lib.Integers.Ptrofs.eq o' o = false from hf)) (by simp)
                all_goals cases h
              · rfl
          | _ => simp [add_equations_builtin_arg]
      | BA_addrglobal id o =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs
          obtain ⟨rfl, rfl⟩ := hs
          cases a with
          | BA_addrglobal id' o' =>
              simp only [add_equations_builtin_arg]
              split
              · rename_i h
                simp only [CallPremises.shapeFits] at hf
                revert h hf
                cases ident_eq id' id <;> intro hf h
                · exact absurd ((show Lib.Integers.Ptrofs.eq o' o = true from h).symm.trans
                    (show Lib.Integers.Ptrofs.eq o' o = false from hf)) (by simp)
                · cases h
              · rfl
          | _ => simp [add_equations_builtin_arg]
      | _ =>
          have hs := barg_shape hx
          cases x' <;> simp only at hs <;> cases a <;>
            simp_all [CallPremises.shapeFits, add_equations_builtin_arg]

theorem debug_step {env : regenv} {t : Trace} {K : Nat → List Nat} {L : IndexSet} :
    ∀ {args : List (builtin_arg reg)} {xs : List (builtin_arg Nat)},
      CallPremises.DebugMatch env K L args xs →
      ∀ {ys : List (builtin_arg loc)}, xs.mapM (allocatedBuiltinArg t.coloring) = .ok ys →
      ∀ {e : eqs}, Below t K L e →
        ∃ e', add_equations_debug_args env args ys e = some e' ∧ Below t K L e'
  | _, _, .done args, ys, hy, e, hb => by
      rw [mapM_barg_nil hy]
      exact ⟨e, by cases args <;> rfl, hb⟩
  | _, _, .keep ha hr, ys, hy, e, hb => by
      obtain ⟨y, ys', rfl, hy1, hys⟩ := mapM_barg_cons hy
      obtain ⟨e1, he1, hb1⟩ := barg_step (env := env) ha hy1 hb
      obtain ⟨e2, he2, hb2⟩ := debug_step hr hys hb1
      exact ⟨e2, by simp only [add_equations_debug_args, he1, he2], hb2⟩
  | _, _, .skip (a := a) (x := x) hf hr, ys, hy, e, hb => by
      have hy' := hy
      obtain ⟨y, ys', rfl, hy1, hys⟩ := mapM_barg_cons hy
      obtain ⟨e2, he2, hb2⟩ := debug_step hr hy' hb
      exact ⟨e2, by simp only [add_equations_debug_args, fits_false x a y e hf hy1, he2], hb2⟩

/-- **The result step of a builtin**: below the key map after it, the result equation is
removed, the result and clobber checks pass, and the rest is below the key map before it. -/
theorem bres_step {env : regenv} {t : Trace} {K K' : Nat → List Nat} {L' L : IndexSet}
    {ef : external_function} {res : builtin_res reg} {xres : builtin_res Nat}
    {res' : builtin_res mreg} (hk : CallPremises.ResKeys res xres K K' L')
    (hkilled : Killed (destroyed_by_builtin ef) (CallPremises.resVar xres) K' L')
    (hres' : allocatedBuiltinResult t.coloring xres = .ok res')
    (hconf : ∀ v, xres = .BR v → ∀ y ∈ L', v ≠ y →
      Loc.diff (ColoringSound.locOf t.coloring v) (ColoringSound.locOf t.coloring y))
    (hkill : ∀ m ∈ destroyed_by_builtin ef, ∀ y ∈ L', y ∉ params_of_builtin_res xres →
      machineIndex m ≠ y → Loc.diff (.R m) (ColoringSound.locOf t.coloring y))
    (hlive : ∀ z ∈ L', z ∉ params_of_builtin_res xres → z ∈ L) {e : eqs} (hb : Below t K' L' e) :
    ∃ e', remove_equations_builtin_res env res res' e = some e' ∧
      builtinResultGuard ef res res' e' = true ∧ Below t K L e' := by
  cases res <;> cases xres <;> simp only [CallPremises.ResKeys] at hk
  · rename_i r v
    obtain ⟨hdk, hother⟩ := hk
    simp only [allocatedBuiltinResult, bind, Except.bind] at hres'
    split at hres'
    · cases hres'
    rename_i mr hmr
    simp only [pure, Except.pure, Except.ok.injEq] at hres'
    subst hres'
    have hd := allocatedRegister_loc' hmr
    let qd : equation := { ekind := .Full, ereg := r, eloc := .R mr }
    have hrest : ∀ q, EqSet.In q (remove_equation qd e).eqs1 → ∃ z ∈ L', z ≠ v ∧ ∃ l,
        t.coloring.locations[z]? = some l ∧ ∃ key ∈ K' z, q = eqOf key l := by
      intro q hq
      obtain ⟨hne, hq⟩ := (mem_remove_equation qd q e).1 hq
      obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := hb q hq
      by_cases hzd : z = v
      · subst hzd
        rw [hd] at hl; cases hl
        exact absurd (by simp only [eqOf, hdk key hkey, qd]) hne
      · exact ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩
    refine ⟨_, rfl, ?_, fun q hq => ?_⟩
    · simp only [builtinResultGuard, params_of_builtin_res, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true]
      refine ⟨⟨reg_unconstrained_ok _ _ fun q hq => ?_, ParMoves.loc_unconstrained_ok _ _ fun q hq => ?_⟩,
        can_undef_ok _ _ fun m hm q hq => ?_⟩
      · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
        exact (hother z hz hzd key hkey).1
      · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
        have := hconf v rfl z hz (Ne.symm hzd)
        rwa [locOf_some hd, locOf_some hl] at this
      · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
        by_cases hmz : machineIndex m = z
        · subst hmz
          rw [hkilled m hm hz (by simpa [CallPremises.resVar] using hzd)] at hkey
          cases hkey
        · have := hkill m hm z hz (by simpa [params_of_builtin_res] using hzd) hmz
          rwa [locOf_some hl] at this
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      exact ⟨z, hlive z hz (by simpa [params_of_builtin_res] using hzd), l, hl, key,
        (hother z hz hzd key hkey).2, rfl⟩
  · simp only [allocatedBuiltinResult, pure, Except.pure, Except.ok.injEq] at hres'
    subst hres'
    refine ⟨e, rfl, ?_, below_pass hk (fun z hz => hlive z hz (by simp [params_of_builtin_res])) hb⟩
    simp only [builtinResultGuard, params_of_builtin_res, List.all_nil, Bool.true_and]
    exact can_undef_below hkilled (fun m hm y hy hmy =>
      hkill m hm y hy (by simp [params_of_builtin_res]) hmy) hb

theorem bargs_any {env : regenv} {t : Trace} {K : Nat → List Nat} {L : IndexSet}
    {ef : external_function} {args : List (builtin_arg reg)} {xs : List (builtin_arg Nat)}
    (h : match ef with
      | .EF_debug .. => CallPremises.DebugMatch env K L args xs
      | _ => CallPremises.ArgsMatch K L args xs)
    {ys : List (builtin_arg loc)} (hy : xs.mapM (allocatedBuiltinArg t.coloring) = .ok ys)
    {e : eqs} (hb : Below t K L e) :
    ∃ e', builtinArgsStep env ef args ys e = some e' ∧ Below t K L e' := by
  cases ef <;> simp only [builtinArgsStep] at h ⊢
  all_goals first
    | exact debug_step h hy hb
    | exact bargs_step h hy hb

/-! ## The final round's blocks and their emitted code -/

open ShapeMatching EntryPremises EntryBlockProof in
/-- The final XTL function is the built one rewritten block-wise. -/
theorem trace_rel {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (h : allocateTrace cfg context f = .ok t) : BlockRel t.initial t.function := by
  rcases (TraceConflicts.trace_final h).1 with he | ⟨sp, rd, n, hs⟩
  · rw [he]; exact eliminateDeadCode_rel _ _
  · exact (eliminateDeadCode_rel _ _).trans (insertSpills_rel _ _ _ hs)

open ShapeMatching in
theorem trace_xshaped {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (h : allocateTrace cfg context f = .ok t) : XShapedFn f t.function := by
  obtain ⟨types, hb⟩ := SlotBuild.trace_initial h
  exact (buildXTL_shaped cfg f types hb).of_rel (trace_rel h)

open ShapeMatching EntryBlockProof in
/-- Distinct blocks of the final round have distinct sources. -/
theorem trace_sources_unique {cfg : CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {t : Trace} (h : allocateTrace cfg context f = .ok t) :
    ∀ (i i' : Nat) (b b' : XBlock), t.function.blocks[i]? = some b →
      t.function.blocks[i']? = some b' → b.source = b'.source → i = i' := by
  obtain ⟨types, hb⟩ := SlotBuild.trace_initial h
  have hr := trace_rel h
  intro i i' b b' hi hi' hs
  have back : ∀ (k : Nat) (c : XBlock), t.function.blocks[k]? = some c →
      ∃ c0 : XBlock, t.initial.blocks[k]? = some c0 ∧ c0.source = c.source := by
    intro k c hk
    have hlt : k < t.initial.blocks.size := hr.size ▸ (Array.getElem?_eq_some_iff.1 hk).1
    obtain ⟨c', hc', hsrc, -⟩ := hr.block k _ (Array.getElem?_eq_getElem hlt)
    rw [hk] at hc'; cases hc'
    exact ⟨_, Array.getElem?_eq_getElem hlt, hsrc.symm⟩
  obtain ⟨c, hc, hcs⟩ := back i b hi
  obtain ⟨c', hc', hcs'⟩ := back i' b' hi'
  exact buildXTL_sources_unique hb i i' c c' hc hc' (by rw [hcs, hcs', hs])

open EntryPremises in
/-- The block loop of `emitLTL` leaves the code of `B` at its source when no later block has that
source. -/
theorem outer_mid (c : Coloring)
    (body : XBlock → PTree.t (List LTL.instruction) × Nat × Nat →
      Except String (ForInStep (PTree.t (List LTL.instruction) × Nat × Nat)))
    (hbody : ∀ block st step, body block st = .ok step → ∃ codeAll slot' rem,
      EmitsAll c block.instructions st.2.1 codeAll slot' ∧
        step = .yield (PTree.set block.source codeAll st.1, slot', rem)) :
    ∀ (blocks : List XBlock) (st r : PTree.t (List LTL.instruction) × Nat × Nat),
      forIn blocks st body = .ok r →
        (∀ s, (∀ B ∈ blocks, B.source ≠ s) → PTree.get s r.1 = PTree.get s st.1) ∧
        ∀ L B R, blocks = L ++ B :: R → (∀ B' ∈ R, B'.source ≠ B.source) →
          ∃ slot codeB slot', st.2.1 ≤ slot ∧ EmitsAll c B.instructions slot codeB slot' ∧
            PTree.get B.source r.1 = some codeB
  | [], st, r, h => by
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨fun _ _ => rfl, fun L B R hL => by cases L <;> simp at hL⟩
  | b :: rest, st, r, h => by
      rw [List.forIn_cons] at h
      obtain ⟨step, hs, h⟩ := XTLFixed.ex_bind_eq_ok h
      obtain ⟨codeAll, slot', rem, hemit, rfl⟩ := hbody b st step hs
      have hmono := EntryBlockProof.emitsAll_slot hemit
      obtain ⟨hget, hmid⟩ := outer_mid c body hbody rest _ r h
      refine ⟨fun s hs' => ?_, fun L B R hL hR => ?_⟩
      · rw [hget s fun B hB => hs' B (List.mem_cons_of_mem _ hB)]
        exact PTree.gso _ _ (Ne.symm (hs' b List.mem_cons_self))
      · cases L with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hL
            obtain ⟨rfl, rfl⟩ := hL
            refine ⟨_, codeAll, _, Nat.le_refl _, hemit, ?_⟩
            rw [hget _ hR]; exact PTree.gss _ _ _
        | cons l L =>
            simp only [List.cons_append, List.cons.injEq] at hL
            obtain ⟨slot, codeB, slot'', h1, h2, h3⟩ := hmid L B R hL.2 hR
            exact ⟨slot, codeB, slot'', Nat.le_trans hmono h1, h2, h3⟩

open EntryPremises EntryBlockProof in
/-- The LTL code at the source of a block with a unique source is the block's emitted code. -/
theorem emitLTL_block {g : XFunction} {c : Coloring} {tg : LTL.function} {a b : Nat}
    (h : emitLTL g c = .ok (tg, a, b))
    (huniq : ∀ (i i' : Nat) (b b' : XBlock), g.blocks[i]? = some b → g.blocks[i']? = some b' →
      b.source = b'.source → i = i')
    {i : Nat} {B : XBlock} (hB : g.blocks[i]? = some B) :
    ∃ slot codeB slot', allocatedStackWords c ≤ slot ∧
      EmitsAll c B.instructions slot codeB slot' ∧ PTree.get B.source tg.fn_code = some codeB := by
  unfold emitLTL at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨r, hr, h⟩ := XTLFixed.ex_bind_eq_ok h
  have hcode : r.1 = tg.fn_code := by
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ rfl
    · cases h
  have key := outer_mid c _ ?hbody _ _ _ hr
  · obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hB
    have hsplit : g.blocks.toList = g.blocks.toList.take i ++ B :: g.blocks.toList.drop (i + 1) := by
      conv => lhs; rw [← List.take_append_drop i g.blocks.toList]
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp [he]
    obtain ⟨slot, codeB, slot', h1, h2, h3⟩ := key.2 _ B _ hsplit fun B' hB' hs => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB'
      have hk' : g.blocks[i + 1 + k]? = some (g.blocks.toList.drop (i + 1))[k] := by
        rw [← Array.getElem?_toList, ← List.getElem?_drop]; exact List.getElem?_eq_getElem hk
      have := huniq _ _ _ _ hk' hB hs
      omega
    exact ⟨slot, codeB, slot', h1, h2, hcode ▸ h3⟩
  case hbody =>
    intro block st step hs
    obtain ⟨x, hx, hs⟩ := XTLFixed.ex_bind_eq_ok hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    have key2 := EntryBlockProof.inner_loop c _ ?hin _ _ _ hx
    · obtain ⟨codeAll, h1, h2⟩ := key2
      refine ⟨codeAll, x.1, x.2.1, h2, ?_⟩
      rw [← hs]; simp only at h1; rw [h1]; rfl
    case hin =>
      intro src st step hs
      obtain ⟨x, hx, hs⟩ := XTLFixed.ex_bind_eq_ok hs
      refine ⟨x.1, x.2, ?_⟩
      split at hs <;> (try split at hs) <;>
        (simp only [pure, Except.pure, Except.ok.injEq] at hs; exact ⟨_, hx, hs.symm⟩)

open EntryPremises in
/-- The LTL code at the source of a final-round block is that block's emitted code. -/
theorem trace_block_code {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (h : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) :
    ∃ slot code slot', allocatedStackWords t.coloring ≤ slot ∧
      EmitsAll t.coloring b.instructions slot code slot' ∧
      PTree.get b.source t.target.fn_code = some code := by
  obtain ⟨a, c, he⟩ := (TraceConflicts.trace_final h).2.2.2
  exact emitLTL_block he (trace_sources_unique h) hb

/-! ## Chaining moves -/

theorem track_moves_append (env : regenv) : ∀ (m1 m2 : List move) (e : eqs),
    track_moves env (m1 ++ m2) e =
      match track_moves env m2 e with
      | none => none
      | some e1 => track_moves env m1 e1
  | [], m2, e => by simp only [List.nil_append, track_moves]; cases track_moves env m2 e <;> rfl
  | .MV s d :: m1, m2, e => by
      simp only [List.cons_append, track_moves, track_moves_append env m1 m2 e]
      cases track_moves env m2 e <;> rfl
  | .MVmakelong a b d :: m1, m2, e => by
      simp only [List.cons_append, track_moves, track_moves_append env m1 m2 e]
      cases track_moves env m2 e <;> rfl
  | .MVlowlong a d :: m1, m2, e => by
      simp only [List.cons_append, track_moves, track_moves_append env m1 m2 e]
      cases track_moves env m2 e <;> rfl
  | .MVhighlong a d :: m1, m2, e => by
      simp only [List.cons_append, track_moves, track_moves_append env m1 m2 e]
      cases track_moves env m2 e <;> rfl

theorem extractsAs_nil : ExtractsAs [] [] := fun _ _ => ⟨rfl, rfl⟩

theorem extractsAs_append {c1 c2 : List LTL.instruction} {m1 m2 : List move}
    (h1 : ExtractsAs c1 m1) (h2 : ExtractsAs c2 m2) : ExtractsAs (c1 ++ c2) (m1 ++ m2) := by
  intro accu rest
  rw [List.append_assoc, (h1 accu _).1, (h1 accu _).2, (h2 _ rest).1, (h2 _ rest).2,
    List.reverse_append, List.append_assoc]
  exact ⟨rfl, rfl⟩

theorem liveAt_split {t : Trace} {i : Nat} {pre : List XInstruction} {x : XInstruction}
    {rest : List XInstruction} :
    liveAt t i (pre ++ x :: rest) pre.length =
        liveBefore t.function x (rest.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) ∧
      liveAt t i (pre ++ x :: rest) (pre.length + 1) =
        rest.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {}) := by
  simp only [liveAt]
  constructor
  · rw [List.drop_left]; rfl
  · rw [show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp,
      show pre.length + 1 = (pre ++ [x]).length by simp, List.drop_left]

open EntryPremises in
/-- **A run of moves**: below the key map after a run of move-like instructions, the moves emitted
for them track to below the key map before it. -/
theorem moves_segment {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hms : MoveStepFacts cfg context f) (hside : MoveSideFacts cfg context f) {t : Trace} (ht : allocateTrace cfg context f = .ok t)
    (env : regenv) {origin : Array (List Nat)} {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) (hne : i ≠ t.function.entry)
    {K : Nat → Nat → List Nat} (hK : Trail env t origin i b.instructions K) :
    ∀ (seg pre post : List XInstruction), b.instructions = pre ++ seg ++ post →
      (∀ x ∈ seg, ShapeMatching.xtok x = .mv) →
      ∀ slot c slot', allocatedStackWords t.coloring ≤ slot → EmitsAll t.coloring seg slot c slot' →
      ∃ mv, ExtractsAs c mv ∧ ∀ e,
        Below t (K (pre.length + seg.length)) (liveAt t i b.instructions (pre.length + seg.length)) e →
        ∃ e', track_moves env mv e = some e' ∧
          Below t (K pre.length) (liveAt t i b.instructions pre.length) e'
  | [], pre, post, _, _, slot, c, slot', _, hem => by
      cases hem
      exact ⟨[], extractsAs_nil, fun e he => ⟨e, rfl, by simpa using he⟩⟩
  | x :: seg, pre, post, hsplit, hmv, slot, c, slot', hslot, hem => by
      cases hem with
      | cons _ _ _ middle _ cx crest hx hrest =>
      have hsplit' : b.instructions = pre ++ x :: (seg ++ post) := by simpa using hsplit
      obtain ⟨mvx, hex, hstep⟩ := hms t ht env i b hb hne pre x (seg ++ post) hsplit'
        (hmv x List.mem_cons_self) slot cx middle hslot hx
        (hside t ht i b hb hne pre x (seg ++ post) hsplit' (hmv x List.mem_cons_self) slot hslot)
      have hsplit2 : b.instructions = (pre ++ [x]) ++ seg ++ post := by simpa using hsplit
      obtain ⟨mvr, her, hrestT⟩ := moves_segment hms hside ht env hb hne hK seg (pre ++ [x]) post hsplit2
        (fun y hy => hmv y (List.mem_cons_of_mem _ hy)) middle crest slot'
        (Nat.le_trans hslot (EntryBlockProof.emitInstruction_slot _ _ _ _ hx)) hrest
      refine ⟨mvx ++ mvr, extractsAs_append hex her, fun e he => ?_⟩
      have hlen : (pre ++ [x]).length + seg.length = pre.length + (x :: seg).length := by
        simp; omega
      obtain ⟨e1, he1, hb1⟩ := hrestT e (by rw [hlen]; exact he)
      obtain ⟨hl0, hl1⟩ := liveAt_split (t := t) (i := i) (pre := pre) (x := x) (rest := seg ++ post)
      rw [← hsplit'] at hl0 hl1
      have hp : pre.length < b.instructions.length := by rw [hsplit']; simp
      have hxp : b.instructions[pre.length] = x := by simp [hsplit']
      have hflow : KeyFlow x (K pre.length) (K (pre.length + 1)) (liveAt t i b.instructions (pre.length + 1)) := by
        have := hK.flow pre.length hp (by rw [hxp]; exact hmv x List.mem_cons_self)
        rwa [hxp] at this
      have hty1 := hK.types (pre.length + 1) (by omega)
      have hty0 := hK.types pre.length (by omega)
      rw [hl1] at hflow hty1
      rw [hl0] at hty0
      have hb1' : Below t (K (pre.length + 1))
          ((seg ++ post).foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) e1 := by
        rw [← hl1]; simpa using hb1
      obtain ⟨e2, he2, hb2⟩ := hstep (K pre.length) (K (pre.length + 1)) e1 hflow hty1 hty0 hb1'
      refine ⟨e2, ?_, by rw [hl0]; exact hb2⟩
      rw [track_moves_append, he1]
      exact he2

/-! ## The annotation is present at every non-entry block -/

/-- `annotation` records start and end equations at the source of every non-entry block. -/
theorem annotation_present {t : Trace} {ann : PTree.t eqs × PTree.t eqs}
    (h : annotation t = .ok ann) {origin : Array (List Nat)} (ho : rangeOrigins t = .ok origin)
    {idx : Nat} {b : XBlock} (hb : t.function.blocks[idx]? = some b)
    (hne : idx ≠ t.function.entry) :
    (PTree.get b.source ann.1).isSome = true ∧ (PTree.get b.source ann.2).isSome = true := by
  let I : Nat → PTree.t eqs × PTree.t eqs → Prop := fun k st =>
    ∀ j < k, ∀ c : XBlock, t.function.blocks[j]? = some c → j ≠ t.function.entry →
      (PTree.get c.source st.1).isSome = true ∧ (PTree.get c.source st.2).isSome = true
  have hO : Outcome [] (I t.function.blocks.size) (annotation t) := by
    unfold annotation
    rw [ho]
    refine Outcome.bind (P := fun o => o = origin) rfl fun o hoo => ?_
    subst o
    split
    next start finish hsf =>
    refine Outcome.bind (P := I t.function.blocks.size) ?_ fun v hv => Outcome.pure hv
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine (LTLReady.Outcome.forIn_range' (allowed := []) I _ _ 0 _ (fun j hj => by omega) ?_).mono
      (fun _ h => h) (fun a ha => by simpa [Std.Legacy.Range.size] using ha)
    intro index st _ hlt hst
    have hlt' : index < t.function.blocks.size := by
      simpa [Std.Legacy.Range.size] using hlt
    split
    · next heq =>
      refine ⟨st, rfl, fun j hj c hc hjne => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hst j hj c hc hjne
      · exact absurd (by simpa using heq) hjne
    · next hne' =>
      split
      · next block hblock =>
        have hok : ∀ (H : Holds) (live : IndexSet) (w : String), Outcome [] (fun _ => True)
            (equationsOf t origin H live w) := fun H live w => by
          obtain ⟨v, hv⟩ := AnnotationEdges.equationsOf_ok t origin H live w
          rw [hv]; trivial
        refine Outcome.bind (hok _ _ _) fun e1 _ => ?_
        refine Outcome.bind (hok _ _ _) fun e2 _ => ?_
        refine Outcome.pure ⟨_, rfl, fun j hj c hc hjne => ?_⟩
        have keep : ∀ (m : PTree.t eqs) (e : eqs) (s : RTL.node),
            (PTree.get s m).isSome = true → (PTree.get s (PTree.set block.source e m)).isSome = true := by
          intro m e s hs
          by_cases hss : s = block.source
          · subst hss; erw [PTree.gss]; rfl
          · erw [PTree.gso _ _ hss]; exact hs
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · obtain ⟨h1, h2⟩ := hst j hj c hc hjne
          exact ⟨keep _ _ _ h1, keep _ _ _ h2⟩
        · rw [hblock] at hc; cases hc
          constructor <;> (erw [PTree.gss]; rfl)
      · next hnone => exact absurd (Array.getElem?_eq_getElem hlt') (hnone _)
  exact hO.of_ok h idx (Array.getElem?_eq_some_iff.1 hb).1 b hb hne

/-! ## The block at a paired node -/

/-- What a paired node `n` of an annotated trace looks like: a non-entry XTL block with source
`n`, its emitted code, the pairing of that code with the RTL instruction, and the annotation at
`n` as the block's start and end equations. -/
structure NodeBlock {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (A : BudgetObligations.Annotated cfg context f) (n : RTL.node) (sh : block_shape) where
  idx : Nat
  block : XBlock
  ins : RTL.instruction
  code : List LTL.instruction
  slot : Nat
  slot' : Nat
  wb : String
  wa : String
  block_get : A.trace.function.blocks[idx]? = some block
  source : block.source = n
  not_entry : idx ≠ A.trace.function.entry
  ins_get : PTree.get n f.fn_code = some ins
  pair : pair_instr_block ins code = some sh
  slot_above : allocatedStackWords A.trace.coloring ≤ slot
  emitted : EntryPremises.EmitsAll A.trace.coloring block.instructions slot code slot'
  before : equationsOf A.trace A.origin ((holdsAtBlocks A.trace A.origin).1[idx]?.getD {})
    (A.trace.liveness.before[idx]?.getD {}) wb = .ok (A.before n)
  after : equationsOf A.trace A.origin ((holdsAtBlocks A.trace A.origin).2[idx]?.getD {})
    (A.trace.liveness.after[idx]?.getD {}) wa = .ok (A.after n)

theorem nodeBlock {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (A : BudgetObligations.Annotated cfg context f) {n : RTL.node} {sh : block_shape}
    (hsh : A.code n = some sh) : Nonempty (NodeBlock A n sh) := by
  have ht := A.trace_ok
  obtain ⟨ins, hins⟩ := BudgetObligations.pair_codes_source hsh
  have hx := trace_xshaped ht
  obtain ⟨blk, hblk, hsrc⟩ := hx.cover n ins hins
  obtain ⟨k, hk⟩ := List.getElem_of_mem hblk
  have hkb : A.trace.function.blocks[k]? = some blk := by
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hk.1]; exact congrArg some hk.2
  have hkne : k ≠ A.trace.function.entry := by
    intro hke
    obtain ⟨e, he, hnone⟩ := hx.entry
    rw [← hke, hkb] at he; cases he
    rw [hsrc, hins] at hnone; cases hnone
  obtain ⟨slot, code, slot', hslot, hem, hcode⟩ := trace_block_code ht hkb
  obtain ⟨hp1, hp2⟩ := annotation_present A.ann_ok A.origin_ok hkb hkne
  have hget := EntryObligation.annotation_get A.ann_ok A.origin_ok (n := n)
  rw [hsrc] at hp1 hp2
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hp1
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hp2
  obtain ⟨i1, b1, wb, hb1, hs1, -, hq1⟩ := hget.1 eb heb
  obtain ⟨i2, b2, wa, hb2, hs2, -, hq2⟩ := hget.2 ea hea
  have u := trace_sources_unique ht
  have e1 : i1 = k := u _ _ _ _ hb1 hkb (hs1.trans hsrc.symm)
  have e2 : i2 = k := u _ _ _ _ hb2 hkb (hs2.trans hsrc.symm)
  have hpair : pair_instr_block ins code = some sh := by
    have := hsh
    unfold BudgetObligations.Annotated.code pair_codes at this
    erw [PTree.gcombine_proof _ rfl, hins, ← hsrc, hcode] at this
    exact this
  refine ⟨⟨k, blk, ins, code, slot, slot', wb, wa, hkb, hsrc, hkne, hins, hpair, hslot, hem, ?_, ?_⟩⟩
  · simp only [BudgetObligations.Annotated.before, heb, Option.getD_some]; exact e1 ▸ hq1
  · simp only [BudgetObligations.Annotated.after, hea, Option.getD_some]; exact e2 ▸ hq2

/-! ## Both ends of a block -/

section Ends

variable {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {A : BudgetObligations.Annotated cfg context f} {n : RTL.node} {sh : block_shape}
  {env : regenv} {K : Nat → Nat → List Nat}

theorem liveAt_length (t : Trace) (i : Nat) (xs : List XInstruction) :
    liveAt t i xs xs.length = t.liveness.after[i]?.getD {} := by
  simp [liveAt]

theorem end_below (N : NodeBlock A n sh)
    (hK : Trail env A.trace A.origin N.idx N.block.instructions K) :
    Below A.trace (K N.block.instructions.length)
      (liveAt A.trace N.idx N.block.instructions N.block.instructions.length) (A.after n) := by
  rw [liveAt_length]
  exact below_of_equationsOf N.after hK.finish

theorem start_le (N : NodeBlock A n sh)
    (hK : Trail env A.trace A.origin N.idx N.block.instructions K) {e : eqs}
    (hb : Below A.trace (K 0) (liveAt A.trace N.idx N.block.instructions 0) e) :
    EqsLe e (A.before n) := by
  have hpost := (trace_liveness cfg context f A.trace A.trace_ok
    (SlotSeparation.trace_predWF A.trace_ok)).2.1
  refine le_of_below N.before ?_ hK.start hb
  simpa [liveAt] using (hpost N.idx N.block N.block_get).2

end Ends

theorem map_xtok_split {xs : List XInstruction} {P Q : List ShapeMatching.Tok}
    (h : xs.map ShapeMatching.xtok = P ++ Q) :
    ∃ xa xb, xs = xa ++ xb ∧ xa.map ShapeMatching.xtok = P ∧ xb.map ShapeMatching.xtok = Q := by
  obtain ⟨xa, xb, h1, h2, h3⟩ := List.map_eq_append_iff.1 h
  exact ⟨xa, xb, h1, h2, h3⟩

theorem allMv_of_map {xs : List XInstruction} {P : List ShapeMatching.Tok}
    (h : xs.map ShapeMatching.xtok = P) (hP : ShapeMatching.AllMv P) :
    ∀ x ∈ xs, ShapeMatching.xtok x = .mv := fun x hx => hP _ (h ▸ List.mem_map_of_mem hx)

theorem xtok_branch {x : XInstruction} {s : RTL.node} (h : ShapeMatching.xtok x = .branch s) :
    x = .branch s := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem extract_branch (accu : List move) (s : RTL.node) :
    extract_moves accu [LTL.Lbranch s] = (accu.reverse, [LTL.Lbranch s]) := rfl

theorem check_succ_self (s : RTL.node) : check_succ s [LTL.Lbranch s] = true :=
  ShapeMatching.check_succ_branch s []

/-! ## Per-shape transfers -/

/-- The premises the per-shape fields are proved from. -/
structure Premises (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : Prop where
  moves : MoveStepFacts cfg context f
  side : MoveSideFacts cfg context f
  keys : ShapeKeys cfg context f env

section Shapes

variable {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function} {env : regenv}
  {A : BudgetObligations.Annotated cfg context f} {n : RTL.node} {sh : block_shape}
  {N_ins : RTL.instruction} {N_idx : Nat} {xs : List XInstruction}

theorem mem_of_get {X : XFunction} {k : Nat} {b : XBlock} (h : X.blocks[k]? = some b) :
    b ∈ X.blocks.toList := by
  obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 h
  rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt

theorem block_tshaped (N : NodeBlock A n sh) :
    ShapeMatching.TShaped N.ins (N.block.instructions.map ShapeMatching.xtok) :=
  (trace_xshaped A.trace_ok).shape N.block (mem_of_get N.block_get) N.ins (by rw [N.source]; exact N.ins_get)

theorem keyTrace (P : Premises cfg context f env) (N : NodeBlock A n sh) (hc : Covered N.ins) :
    ∃ K, KeyTrace env A.trace A.origin f.fn_sig N.ins N.idx N.block.instructions K :=
  P.keys A.trace A.origin A.trace_ok A.origin_ok N.idx N.block N.block_get N.not_entry N.ins
    (by rw [N.source]; exact N.ins_get) hc

theorem pair_nop {ins : RTL.instruction} {b : List LTL.instruction} {mv : moves} {s : RTL.node}
    (h : pair_instr_block ins b = some (.BSnop mv s)) : ins = .Inop s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem emits_branch {c : Coloring} {s : RTL.node} {slot slot' : Nat} {code : List LTL.instruction}
    (h : EmitsAll c [.branch s] slot code slot') : code = [.Lbranch s] := by
  cases h with
  | cons _ _ _ _ _ first others he hn =>
      cases hn
      simp only [emitInstruction, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
      rw [← he.1]; rfl

/-- **Nop blocks.** -/
theorem nop_ok (P : Premises cfg context f env) {mv : moves} {s : RTL.node}
    (hsh : A.code n = some (.BSnop mv s)) :
    ShapeObligations.TransferOK cfg f env (.BSnop mv s) (A.after n) (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Inop s := pair_nop N.pair
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, hms, htok⟩ := ht
  obtain ⟨xa, xb, hsplit, ha, hbtok⟩ := map_xtok_split htok
  obtain ⟨y, rfl⟩ : ∃ y, xb = [y] := by
    rcases xb with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp at hbtok
    · exact ⟨y, rfl⟩
    · simp at hbtok
  have hy : y = .branch s := xtok_branch (by simpa using hbtok)
  subst hy
  have hem := N.emitted
  rw [hsplit] at hem
  obtain ⟨mid, ca, cb, hea, heb, hcode⟩ := EntryBlockProof.emitsAll_append hem
  rw [emits_branch heb] at hcode
  obtain ⟨mv0, hex, htr⟩ := moves_segment P.moves P.side A.trace_ok env N.block_get N.not_entry hK.trail
    xa [] [.branch s] (by simp [hsplit]) (allMv_of_map ha hms) N.slot ca mid N.slot_above hea
  have hpair := N.pair
  rw [hins, hcode] at hpair
  have hmv : mv = mv0 := by
    simp only [pair_instr_block, (hex [] _).1, List.append_nil, extract_branch, List.reverse_reverse,
      check_succ_self, ↓reduceIte, Option.some.injEq] at hpair
    injection hpair with h1
    exact h1.symm
  subst hmv
  -- the bound at the branch
  have hlen : xa.length < N.block.instructions.length := by rw [hsplit]; simp
  have hstep := hK.step xa.length hlen
  have hxb : N.block.instructions[xa.length] = .branch s := by simp [hsplit]
  rw [hxb] at hstep
  obtain ⟨hl0, hl1⟩ := liveAt_split (t := A.trace) (i := N.idx) (pre := xa) (x := .branch s)
    (rest := [])
  rw [← hsplit] at hl0 hl1
  have hend := end_below N hK.trail
  have hlenxs : N.block.instructions.length = xa.length + 1 := by rw [hsplit]; simp
  rw [hlenxs, hl1] at hend
  have hbr : Below A.trace (K xa.length) (liveAt A.trace N.idx N.block.instructions xa.length)
      (A.after n) := by
    rw [hl0]
    simp only [LocalKeys] at hstep
    rw [hl1] at hstep
    exact below_pass hstep (fun z hz => by simpa [liveBefore] using hz) hend
  obtain ⟨e', he', hb'⟩ := htr (A.after n) (by simpa using hbr)
  exact ⟨e', he', start_le N hK.trail (by simpa using hb')⟩

/-- A block that starts with moves: the moves track from the bound before the rest of the block to
below the start annotation, and `extract_moves` reads them off the front of the code. -/
theorem prefix_moves (P : Premises cfg context f env) (N : NodeBlock A n sh)
    {K : Nat → Nat → List Nat}
    (hK : Trail env A.trace A.origin N.idx N.block.instructions K)
    {ms Q : List ShapeMatching.Tok} (hms : ShapeMatching.AllMv ms)
    (htok : N.block.instructions.map ShapeMatching.xtok = ms ++ Q) :
    ∃ (xa xb : List XInstruction) (mid : Nat) (cb : List LTL.instruction) (mv0 : List move),
      N.block.instructions = xa ++ xb ∧ xb.map ShapeMatching.xtok = Q ∧
      allocatedStackWords A.trace.coloring ≤ mid ∧ EmitsAll A.trace.coloring xb mid cb N.slot' ∧
      (∀ accu : List move, extract_moves accu N.code = extract_moves (mv0.reverse ++ accu) cb ∧
        extract_moves_ext accu N.code = extract_moves_ext (mv0.reverse ++ accu) cb) ∧
      ∀ e, Below A.trace (K xa.length) (liveAt A.trace N.idx N.block.instructions xa.length) e →
        ∃ e', track_moves env mv0 e = some e' ∧ EqsLe e' (A.before n) := by
  obtain ⟨xa, xb, hsplit, ha, hbtok⟩ := map_xtok_split htok
  have hem := N.emitted
  rw [hsplit] at hem
  obtain ⟨mid, ca, cb, hea, heb, hcode⟩ := EntryBlockProof.emitsAll_append hem
  obtain ⟨mv0, hex, htr⟩ := moves_segment P.moves P.side A.trace_ok env N.block_get N.not_entry hK
    xa [] xb (by simp [hsplit]) (allMv_of_map ha hms) N.slot ca mid N.slot_above hea
  refine ⟨xa, xb, mid, cb, mv0, hsplit, hbtok,
    Nat.le_trans N.slot_above (EntryBlockProof.emitsAll_slot hea), heb,
    fun accu => by rw [hcode]; exact hex accu cb, fun e he => ?_⟩
  obtain ⟨e', he', hb'⟩ := htr e (by simpa using he)
  exact ⟨e', he', start_le N hK (by simpa using hb')⟩

theorem pair_return {ins : RTL.instruction} {b : List LTL.instruction} {arg : Option reg}
    {mv : moves} (h : pair_instr_block ins b = some (.BSreturn arg mv)) : ins = .Ireturn arg := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_ret {x : XInstruction} (h : ShapeMatching.xtok x = .ret) : ∃ xs, x = .ret xs := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem emits_ret {c : Coloring} {xs : List Nat} {slot slot' : Nat} {code : List LTL.instruction}
    (h : EmitsAll c [.ret xs] slot code slot') : code = [.Lreturn] := by
  cases h with
  | cons _ _ _ _ _ first others he hn =>
      cases hn
      simp only [emitInstruction, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
      rw [← he.1]; rfl

theorem single_of_map {xb : List XInstruction} {t : ShapeMatching.Tok}
    (h : xb.map ShapeMatching.xtok = [t]) : ∃ y, xb = [y] ∧ ShapeMatching.xtok y = t := by
  rcases xb with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · simp at h
  · exact ⟨y, rfl, by simpa using h⟩
  · simp at h

/-- **Return blocks.** -/
theorem return_ok (P : Premises cfg context f env) {arg : Option reg} {mv : moves}
    (hsh : A.code n = some (.BSreturn arg mv)) :
    ShapeObligations.TransferOK cfg f env (.BSreturn arg mv) (A.after n) (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Ireturn arg := pair_return N.pair
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, hms, htok⟩ := ht
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, -, heb, hext, htr⟩ := prefix_moves P N hK.trail hms htok
  obtain ⟨y, rfl, hy⟩ := single_of_map hbtok
  obtain ⟨rs, rfl⟩ := xtok_ret hy
  rw [emits_ret heb] at hext
  have hpair := N.pair
  rw [hins] at hpair
  have hmv : mv = mv0 := by
    cases arg <;>
    · simp only [pair_instr_block, (hext []).2, List.append_nil] at hpair
      simp only [extract_moves_ext, List.reverse_reverse, Option.some.injEq] at hpair
      injection hpair with _ h1
      simpa using h1.symm
  subst hmv
  have hlen : xa.length < N.block.instructions.length := by rw [hsplit]; simp
  have hstep := hK.step xa.length hlen
  have hxb : N.block.instructions[xa.length] = .ret rs := by simp [hsplit]
  rw [hxb, hins] at hstep
  obtain ⟨hl0, -⟩ := liveAt_split (t := A.trace) (i := N.idx) (pre := xa) (x := .ret rs) (rest := [])
  rw [← hsplit] at hl0
  cases arg with
  | none =>
      obtain ⟨e', he', hle⟩ := htr empty_eqs (below_empty _ _ _)
      exact ⟨e', he', hle⟩
  | some arg =>
      obtain ⟨r, m, rfl, hkey, hres, hloc⟩ := hstep
      have hb : Below A.trace (K xa.length) (liveAt A.trace N.idx N.block.instructions xa.length)
          (add_equation { ekind := .Full, ereg := arg, eloc := .R m } empty_eqs) := by
        intro q hq
        rcases (mem_add_equation _ q _).1 hq with rfl | hq
        · refine ⟨r, ?_, _, hloc, _, hkey, (eqOf_regKey _ _).symm⟩
          rw [hl0]; simp [liveBefore, mem_setOfList]
        · exact False.elim (EqSet.empty_1 q hq)
      obtain ⟨e', he', hle⟩ := htr _ hb
      refine ⟨e', ?_, hle⟩
      simp only [transfer_aux, add_equations_res, hres]
      exact he'

theorem mapM_allocatedRegister {c : Coloring} :
    ∀ {xs : List Nat} {rs : List mreg}, xs.mapM (allocatedRegister c) = .ok rs →
      rs.length = xs.length ∧ ∀ j (h1 : j < xs.length) (h2 : j < rs.length),
        c.locations[xs[j]]? = some (.R rs[j])
  | [], rs, h => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, fun j h1 => by simp at h1⟩
  | x :: xs, rs, h => by
      rw [List.mapM_cons] at h
      obtain ⟨r, hr, h⟩ := XTLFixed.ex_bind_eq_ok h
      obtain ⟨rs', hrs', h⟩ := XTLFixed.ex_bind_eq_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hlen, hloc⟩ := mapM_allocatedRegister hrs'
      have hx : c.locations[x]? = some (.R r) := by
        unfold allocatedRegister allocatedLocation at hr
        revert hr
        cases c.locations[x]? with
        | none => intro hr; cases hr
        | some l =>
            cases l <;> simp [bind, Except.bind, pure, Except.pure, throw, throwThe,
              MonadExceptOf.throw] <;> intro h <;> rw [h]
      refine ⟨by simp [hlen], fun j h1 h2 => ?_⟩
      cases j with
      | zero => simpa using hx
      | succ j => simpa using hloc j (by simpa using h1) (by simpa using h2)

/-- Nothing live after a store, condition or jump table sits in a register it destroys, unless it
is that register's own variable. -/
theorem killed_at {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) {pre : List XInstruction} {x : XInstruction}
    {post : List XInstruction} (hsplit : b.instructions = pre ++ x :: post) {ms : List mreg}
    (hedges : ∀ m ∈ ms, (machineIndex m,
      post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) ∈
        InterferenceSound.requiredEdges cfg x
          (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {}))) :
    ∀ m ∈ ms, ∀ y ∈ post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {}),
      machineIndex m ≠ y → Loc.diff (.R m) (ColoringSound.locOf t.coloring y) :=
  fun m hm y hy hne => TraceConflicts.trace_killed ht i b hb pre x post hsplit m _ (hedges m hm) y hy hne

/-- The last instruction `y` of a block: the end annotation is below the key map after it, and
the key relation of `y` holds. -/
theorem last_setup (N : NodeBlock A n sh) {K : Nat → Nat → List Nat}
    (hK : KeyTrace env A.trace A.origin f.fn_sig N.ins N.idx N.block.instructions K)
    {xa : List XInstruction} {y : XInstruction} (hsplit : N.block.instructions = xa ++ [y]) :
    Below A.trace (K (xa.length + 1)) (A.trace.liveness.after[N.idx]?.getD {}) (A.after n) ∧
      liveAt A.trace N.idx N.block.instructions xa.length =
        liveBefore A.trace.function y (A.trace.liveness.after[N.idx]?.getD {}) ∧
      LocalKeys A.trace f.fn_sig N.ins y (K xa.length) (K (xa.length + 1))
        (A.trace.liveness.after[N.idx]?.getD {})
        (liveBefore A.trace.function y (A.trace.liveness.after[N.idx]?.getD {})) := by
  have hlen : xa.length < N.block.instructions.length := by rw [hsplit]; simp
  have hstep := hK.step xa.length hlen
  have hxb : N.block.instructions[xa.length] = y := by simp [hsplit]
  rw [hxb] at hstep
  obtain ⟨hl0, hl1⟩ := liveAt_split (t := A.trace) (i := N.idx) (pre := xa) (x := y) (rest := [])
  rw [← hsplit] at hl0 hl1
  simp only [List.foldr_nil] at hl0 hl1
  have hend := end_below N hK.trail
  have hlenxs : N.block.instructions.length = xa.length + 1 := by rw [hsplit]; simp
  rw [hlenxs] at hend
  rw [hl0, hl1] at hstep
  rw [hl1] at hend
  exact ⟨hend, hl0, hstep⟩

theorem pair_cond {ins : RTL.instruction} {b : List LTL.instruction} {cond : X86.Op.condition}
    {args : List reg} {mv : moves} {args' : List mreg} {s1 s2 : RTL.node}
    (h : pair_instr_block ins b = some (.BScond cond args mv args' s1 s2)) :
    ins = .Icond cond args s1 s2 := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_cond {x : XInstruction} {cond : X86.Op.condition} {s1 s2 : RTL.node}
    (h : ShapeMatching.xtok x = .cond cond s1 s2) : ∃ xs, x = .cond cond xs s1 s2 := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem emits_one {c : Coloring} {x : XInstruction} {slot slot' : Nat}
    {code : List LTL.instruction} (h : EmitsAll c [x] slot code slot') :
    emitInstruction c x slot = .ok (code, slot') := by
  cases h with
  | cons _ _ _ _ _ first others he hn => cases hn; simpa using he

/-- **Condition blocks.** -/
theorem cond_ok (P : Premises cfg context f env) {cond : X86.Op.condition} {args : List reg}
    {mv : moves} {args' : List mreg} {s1 s2 : RTL.node}
    (hsh : A.code n = some (.BScond cond args mv args' s1 s2)) :
    ShapeObligations.TransferOK cfg f env (.BScond cond args mv args' s1 s2) (A.after n)
      (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Icond cond args s1 s2 := pair_cond N.pair
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, hms, htok⟩ := ht
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, -, heb, hext, htr⟩ := prefix_moves P N hK.trail hms htok
  obtain ⟨y, rfl, hy⟩ := single_of_map hbtok
  obtain ⟨xargs, rfl⟩ := xtok_cond hy
  have he := emits_one heb
  simp only [emitInstruction, bind, Except.bind] at he
  split at he
  · cases he
  rename_i args'' hargs''
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have hpair := N.pair
  rw [hins] at hpair
  simp only [pair_instr_block, (hext []).1, List.append_nil] at hpair
  simp only [extract_moves, List.reverse_reverse] at hpair
  split at hpair
  · rename_i hc
    simp only [Option.some.injEq] at hpair
    injection hpair with _ _ hmv hargs
    subst hmv hargs
    obtain ⟨hend, hl0, hstep⟩ := last_setup N hK hsplit
    rw [hins] at hstep
    obtain ⟨hpass, hak, hkilled⟩ := hstep
    obtain ⟨hlen, hloc⟩ := mapM_allocatedRegister hargs''
    have hsplit' : N.block.instructions = xa ++ .cond cond xargs s1 s2 :: [] := hsplit
    have hkill := killed_at A.trace_ok N.block_get hsplit' (ms := destroyed_by_cond cond)
      (fun m hm => by simp [InterferenceSound.requiredEdges]; exact ⟨m, hm, rfl⟩)
    obtain ⟨hcu, e1, he1, hb1⟩ := args_step hpass
      (fun z hz => by simp [liveBefore, mem_addUses, hz]) hak hkilled (by simpa using hkill) hlen hloc hend
    obtain ⟨e', he', hle⟩ := htr e1 (by rw [hl0]; exact hb1)
    refine ⟨e', ?_, hle⟩
    simp only [transfer_aux, hcu, ↓reduceIte, he1]
    exact he'
  · cases hpair

theorem pair_jumptable {ins : RTL.instruction} {b : List LTL.instruction} {arg : reg}
    {mv : moves} {arg' : mreg} {tbl : List RTL.node}
    (h : pair_instr_block ins b = some (.BSjumptable arg mv arg' tbl)) :
    ins = .Ijumptable arg tbl := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_jumptable {x : XInstruction} {tbl : List RTL.node}
    (h : ShapeMatching.xtok x = .jumptable tbl) : ∃ xa, x = .jumptable xa tbl := by
  cases x <;> simp_all [ShapeMatching.xtok]

/-- **Jump-table blocks.** -/
theorem jumptable_ok (P : Premises cfg context f env) {arg : reg} {mv : moves} {arg' : mreg}
    {tbl : List RTL.node} (hsh : A.code n = some (.BSjumptable arg mv arg' tbl)) :
    ShapeObligations.TransferOK cfg f env (.BSjumptable arg mv arg' tbl) (A.after n)
      (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Ijumptable arg tbl := pair_jumptable N.pair
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, hms, htok⟩ := ht
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, -, heb, hext, htr⟩ := prefix_moves P N hK.trail hms htok
  obtain ⟨y, rfl, hy⟩ := single_of_map hbtok
  obtain ⟨xr, rfl⟩ := xtok_jumptable hy
  have he := emits_one heb
  simp only [emitInstruction, bind, Except.bind] at he
  split at he
  · cases he
  rename_i r hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have hpair := N.pair
  rw [hins] at hpair
  simp only [pair_instr_block, (hext []).1, List.append_nil] at hpair
  simp only [extract_moves, List.reverse_reverse] at hpair
  split at hpair
  · simp only [Option.some.injEq] at hpair
    injection hpair with _ hmv hr'
    subst hmv hr'
    obtain ⟨hend, hl0, hstep⟩ := last_setup N hK hsplit
    rw [hins] at hstep
    obtain ⟨hpass, hak, hkilled⟩ := hstep
    have hr1 : [xr].mapM (allocatedRegister A.trace.coloring) = .ok [r] := by
      simp [List.mapM_cons, hr, bind, Except.bind, pure, Except.pure]
    obtain ⟨hlen, hloc⟩ := mapM_allocatedRegister hr1
    have hsplit' : N.block.instructions = xa ++ .jumptable xr tbl :: [] := hsplit
    have hkill := killed_at A.trace_ok N.block_get hsplit' (ms := destroyed_by_jumptable)
      (fun m hm => by simp [InterferenceSound.requiredEdges]; exact ⟨m, hm, rfl⟩)
    obtain ⟨hcu, e1, he1, hb1⟩ := args_step hpass
      (fun z hz => by simp [liveBefore, mem_insert', hz]) hak hkilled (by simpa using hkill) hlen
      hloc hend
    simp only [add_equations, Option.some.injEq] at he1
    subst he1
    obtain ⟨e', he', hle⟩ := htr _ (by rw [hl0]; exact hb1)
    refine ⟨e', ?_, hle⟩
    simp only [transfer_aux, hcu, ↓reduceIte]
    exact he'
  · cases hpair

/-- The key relation at an interior instruction `y`, with the live sets read off the rest of the
block. -/
theorem pos_step {K : Nat → Nat → List Nat}
    (hK : KeyTrace env A.trace A.origin f.fn_sig N_ins N_idx xs K)
    {xa rest : List XInstruction} {y : XInstruction} (hsplit : xs = xa ++ y :: rest) :
    liveAt A.trace N_idx xs xa.length =
        liveBefore A.trace.function y
          (rest.foldr (liveBefore A.trace.function) (A.trace.liveness.after[N_idx]?.getD {})) ∧
      liveAt A.trace N_idx xs (xa.length + 1) =
        rest.foldr (liveBefore A.trace.function) (A.trace.liveness.after[N_idx]?.getD {}) ∧
      LocalKeys A.trace f.fn_sig N_ins y (K xa.length) (K (xa.length + 1))
        (rest.foldr (liveBefore A.trace.function) (A.trace.liveness.after[N_idx]?.getD {}))
        (liveBefore A.trace.function y
          (rest.foldr (liveBefore A.trace.function) (A.trace.liveness.after[N_idx]?.getD {}))) := by
  have hlen : xa.length < xs.length := by rw [hsplit]; simp
  have hstep := hK.step xa.length hlen
  have hxb : xs[xa.length] = y := by simp [hsplit]
  rw [hxb] at hstep
  obtain ⟨hl0, hl1⟩ := liveAt_split (t := A.trace) (i := N_idx) (pre := xa) (x := y) (rest := rest)
  rw [← hsplit] at hl0 hl1
  rw [hl0, hl1] at hstep
  exact ⟨hl0, hl1, hstep⟩

theorem pair_store {ins : RTL.instruction} {b : List LTL.instruction} {chunk : memory_chunk}
    {addr : X86.Op.addressing} {args : List reg} {src : reg} {mv : moves} {args' : List mreg}
    {src' : mreg} {s : RTL.node}
    (h : pair_instr_block ins b = some (.BSstore chunk addr args src mv args' src' s)) :
    ins = .Istore chunk addr args src s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_store {x : XInstruction} {chunk : memory_chunk} {addr : X86.Op.addressing}
    (h : ShapeMatching.xtok x = .store chunk addr) : ∃ xs xv, x = .store chunk addr xs xv := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem pair_of_map {xb : List XInstruction} {t u : ShapeMatching.Tok}
    (h : xb.map ShapeMatching.xtok = [t, u]) : ∃ y z, xb = [y, z] ∧ ShapeMatching.xtok y = t ∧
      ShapeMatching.xtok z = u := by
  rcases xb with _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h; exact ⟨y, z, rfl, h.1, h.2⟩
  · simp at h

/-- **Store blocks.** -/
theorem store_ok (P : Premises cfg context f env) {chunk : memory_chunk} {addr : X86.Op.addressing}
    {args : List reg} {src : reg} {mv : moves} {args' : List mreg} {src' : mreg} {s : RTL.node}
    (hsh : A.code n = some (.BSstore chunk addr args src mv args' src' s)) :
    ShapeObligations.TransferOK cfg f env (.BSstore chunk addr args src mv args' src' s)
      (A.after n) (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Istore chunk addr args src s := pair_store N.pair
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, hms, htok⟩ := ht
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, -, heb, hext, htr⟩ := prefix_moves P N hK.trail hms htok
  obtain ⟨y, z, rfl, hy, hz⟩ := pair_of_map hbtok
  obtain ⟨xargs, xv, rfl⟩ := xtok_store hy
  have hz' := xtok_branch hz
  subst hz'
  obtain ⟨m2, c1, c2, he1, he2, hcb⟩ :=
    EntryBlockProof.emitsAll_append (P := [.store chunk addr xargs xv]) (Q := [.branch s]) heb
  rw [emits_branch he2] at hcb
  have he := emits_one he1
  simp only [emitInstruction, bind, Except.bind] at he
  split at he
  · cases he
  rename_i args'' hargs''
  split at he
  · cases he
  rename_i r hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  subst hcb
  have hpair := N.pair
  rw [hins] at hpair
  simp only [pair_instr_block, (hext []).1, List.append_nil] at hpair
  simp only [List.cons_append, List.nil_append, extract_moves, List.reverse_reverse,
    ShapeMatching.splitlong_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpair
  split at hpair
  · simp only [Option.some.injEq] at hpair
    injection hpair with _ _ _ _ hmv hargs hsrc
    subst hmv hargs hsrc
    -- the branch passes keys through
    have hsplit2 : N.block.instructions = (xa ++ [.store chunk addr xargs xv]) ++ [.branch s] := by
      simpa using hsplit
    obtain ⟨hend, hlb, hbr⟩ := last_setup N hK hsplit2
    simp only [LocalKeys] at hbr
    have hbelow1 : Below A.trace (K (xa.length + 1)) (A.trace.liveness.after[N.idx]?.getD {})
        (A.after n) := by
      have := below_pass hbr (fun z hz => by simpa [liveBefore] using hz) (by simpa using hend)
      simpa [liveBefore] using this
    -- the store
    have hsplit1 : N.block.instructions = xa ++ .store chunk addr xargs xv :: [.branch s] := by
      simpa using hsplit
    obtain ⟨hl0, -, hstep⟩ := pos_step hK hsplit1
    simp only [List.foldr_cons, List.foldr_nil, liveBefore, LocalKeys] at hstep hl0
    rw [hins] at hstep
    obtain ⟨hpass, hak, hkilled⟩ := hstep
    have hr1 : (xv :: xargs).mapM (allocatedRegister A.trace.coloring) = .ok (r :: args'') := by
      simp [List.mapM_cons, hr, hargs'', bind, Except.bind, pure, Except.pure]
    obtain ⟨hlen, hloc⟩ := mapM_allocatedRegister hr1
    have hkill := killed_at A.trace_ok N.block_get hsplit1 (ms := destroyed_by_store chunk addr)
      (fun m hm => by simp [InterferenceSound.requiredEdges, liveBefore]; exact ⟨m, hm, rfl⟩)
    simp only [List.foldr_cons, List.foldr_nil, liveBefore] at hkill
    obtain ⟨hcu, e1, he1, hb1⟩ := args_step hpass
      (fun z hz => by simp [mem_addUses, mem_insert', hz]) hak hkilled hkill hlen hloc hbelow1
    obtain ⟨e', he', hle⟩ := htr e1 (by rw [hl0]; exact hb1)
    refine ⟨e', ?_, hle⟩
    simp only [transfer_aux, hcu, ↓reduceIte, he1]
    exact he'
  · cases hpair

/-! ## Operations and loads -/

/-- The use/def step, keeping the argument equations as added: each result equation is one of a
variable other than `d` live across, or an argument equation. -/
theorem useDef_core {t : Trace} {K' : Nat → List Nat} {L' : IndexSet} {args : List reg}
    {res : reg} {d : Nat} {ms : List mreg} {args' : List mreg} {res' : mreg}
    (hdk : ∀ k ∈ K' d, PArith.BinPos.Pos.of_nat k = res)
    (hother : ∀ z ∈ L', z ≠ d → ∀ k ∈ K' z, PArith.BinPos.Pos.of_nat k ≠ res)
    (hkilled : Killed ms (some d) K' L')
    (hd : t.coloring.locations[d]? = some (.R res'))
    (hconf : ∀ y ∈ L', d ≠ y → Loc.diff (ColoringSound.locOf t.coloring d)
      (ColoringSound.locOf t.coloring y))
    (hkill : ∀ m ∈ ms, ∀ y ∈ L', y ≠ d → machineIndex m ≠ y →
      Loc.diff (.R m) (ColoringSound.locOf t.coloring y))
    (hlen : args.length = args'.length)
    {e : eqs} (hb : Below t K' L' e) :
    ∃ e', transfer_use_def args res args' res' ms e = some e' ∧ ∀ q, EqSet.In q e'.eqs1 →
      (∃ z ∈ L', z ≠ d ∧ ∃ l, t.coloring.locations[z]? = some l ∧ ∃ key ∈ K' z, q = eqOf key l) ∨
        ∃ j, ∃ (h1 : j < args.length) (h2 : j < args'.length),
          q = { ekind := .Full, ereg := args[j], eloc := .R args'[j] } := by
  let qd : equation := { ekind := .Full, ereg := res, eloc := .R res' }
  have hrest : ∀ q, EqSet.In q (remove_equation qd e).eqs1 → ∃ z ∈ L', z ≠ d ∧ ∃ l,
      t.coloring.locations[z]? = some l ∧ ∃ key ∈ K' z, q = eqOf key l := by
    intro q hq
    obtain ⟨hne, hq⟩ := (mem_remove_equation qd q e).1 hq
    obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := hb q hq
    by_cases hzd : z = d
    · subst hzd
      rw [hd] at hl; cases hl
      exact absurd (by simp only [eqOf, hdk key hkey, qd]) hne
    · exact ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩
  have hcheck : (reg_loc_unconstrained res (.R res') (remove_equation qd e) &&
      can_undef ms (remove_equation qd e)) = true := by
    simp only [reg_loc_unconstrained, Bool.and_eq_true]
    refine ⟨⟨reg_unconstrained_ok _ _ fun q hq => ?_, ParMoves.loc_unconstrained_ok _ _ fun q hq => ?_⟩,
      can_undef_ok _ _ fun m hm q hq => ?_⟩
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      exact hother z hz hzd key hkey
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      have := hconf z hz (Ne.symm hzd)
      rwa [locOf_some hd, locOf_some hl] at this
    · obtain ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ := hrest q hq
      by_cases hmz : machineIndex m = z
      · subst hmz
        rw [hkilled m hm hz (by simpa using hzd)] at hkey
        cases hkey
      · have := hkill m hm z hz hzd hmz
        rwa [locOf_some hl] at this
  obtain ⟨e', he', hspec⟩ := add_equations_spec args args' (remove_equation qd e) hlen
  refine ⟨e', ?_, fun q hq => ?_⟩
  · simp only [transfer_use_def]
    rw [if_pos hcheck]
    exact he'
  · rcases hspec q hq with hq | h
    · exact .inl (hrest q hq)
    · exact .inr h

/-- Tracking through a register-to-register move `b := a`: equations at `b` move to `a`. -/
theorem track_reg_move (env : regenv) (a b : mreg) (e : eqs) :
    ∃ e', track_moves env [.MV (.R a) (.R b)] e = some e' ∧ ∀ q', EqSet.In q' e'.eqs1 →
      ∃ q, EqSet.In q e.eqs1 ∧ q'.ekind = q.ekind ∧ q'.ereg = q.ereg ∧
        q'.eloc = ParMoves.ren (.R b) (.R a) q.eloc := by
  obtain ⟨e', he', hq⟩ := ParMoves.subst_loc_ok (.R b) (.R a) e fun q _ => by
    cases hl : q.eloc with
    | R m => by_cases hm : m = b
             · exact .inl (by rw [hm])
             · exact .inr (by simp only [Loc.diff]; exact Ne.symm hm)
    | S _ _ _ => exact .inr trivial
  refine ⟨e', ?_, hq⟩
  simp only [track_moves, destroyed_by_move, destroyed_by_op, can_undef_except, well_typed_move,
    Bool.and_self, ↓reduceIte]
  exact he'

theorem extractsAs_regmove (a b : mreg) :
    ExtractsAs [.Lop .Omove [a] b] [.MV (.R a) (.R b)] := fun _ _ => ⟨rfl, rfl⟩

theorem regEqual_iff {a b : mreg} : regEqual a b = true ↔ a = b := by
  unfold regEqual
  cases h : mreg_eq a b <;> simp_all

/-- **The operation step**, including the two-address move: below the key map after an XTL
operation, the use/def step and the move before it land below the key map before it. -/
theorem op_core_step {t : Trace} (env : regenv) {K K' : Nat → List Nat} {L' L : IndexSet}
    {o : X86.Op.operation} {args : List reg} {res : reg} {xargs : List Nat} {d : Nat}
    (hk : DefKeys args res xargs d (destroyed_by_op o) K K' L' L)
    (hconf : ∀ y ∈ L', d ≠ y → Loc.diff (ColoringSound.locOf t.coloring d)
      (ColoringSound.locOf t.coloring y))
    (hkill : ∀ m ∈ destroyed_by_op o, ∀ y ∈ L', y ≠ d → machineIndex m ≠ y →
      Loc.diff (.R m) (ColoringSound.locOf t.coloring y))
    (hlive : ∀ z ∈ L', z ≠ d → z ∈ L)
    {slot slot' : Nat} {code : List LTL.instruction}
    (hem : emitInstruction t.coloring (.op o xargs d) slot = .ok (code, slot')) :
    ∃ (c2 : List LTL.instruction) (args' : List mreg) (dst : mreg) (mv2 : List move),
      code = c2 ++ [.Lop o args' dst] ∧ ExtractsAs c2 mv2 ∧ args'.length = xargs.length ∧
      ∀ e, Below t K' L' e → ∃ e2, transfer_use_def args res args' dst (destroyed_by_op o) e = some e2 ∧
        ∃ e3, track_moves env mv2 e2 = some e3 ∧ Below t K L e3 := by
  simp only [emitInstruction, bind, Except.bind] at hem
  split at hem
  · cases hem
  rename_i args'' hargs
  split at hem
  · cases hem
  rename_i dst hdst
  have hd : t.coloring.locations[d]? = some (.R dst) :=
    (mapM_allocatedRegister (xs := [d]) (rs := [dst])
      (by simp [List.mapM_cons, hdst, bind, Except.bind, pure, Except.pure])).2 0 (by simp) (by simp)
  obtain ⟨hlen, hloc⟩ := mapM_allocatedRegister hargs
  have plain : ∀ e, Below t K' L' e →
      ∃ e2, transfer_use_def args res args'' dst (destroyed_by_op o) e = some e2 ∧
        ∃ e3, track_moves env [] e2 = some e3 ∧ Below t K L e3 := by
    intro e he
    obtain ⟨e2, he2, hb2⟩ := useDef_step hk hd hconf hkill hlive hlen hloc he
    exact ⟨e2, he2, e2, rfl, hb2⟩
  split at hem
  · split at hem
    · rename_i _ src rest
      split at hem
      · rename_i hchk
        split at hem
        · cases hem
        rename_i c2 hc2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hem
        obtain ⟨rfl, -⟩ := hem
        unfold emitMove at hc2
        split at hc2
        · -- `src = dst`: no move
          rename_i heq
          simp only [Except.ok.injEq] at hc2
          subst hc2
          have hsd : src = dst := by
            have := EntryBlockProof.locEqual_eq heq
            cases this; rfl
          subst hsd
          exact ⟨[], src :: rest, src, [], rfl, extractsAs_nil, hlen, plain⟩
        · simp only [Except.ok.injEq] at hc2
          subst hc2
          rename_i hneq
          have hsd : src ≠ dst := by
            intro h; subst h; apply hneq; unfold locEqual
            cases hc : Loc.eq (.R src) (.R src) with
            | left => rfl
            | right hn => exact absurd rfl hn
          have hnot : dst ∉ rest := by
            intro hm
            simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false] at hchk
            rcases hchk with h | h
            · exact hsd (regEqual_iff.1 h)
            · exact h dst hm (regEqual_iff.2 rfl)
          obtain ⟨hdk, hother, hak, hkilled⟩ := hk
          refine ⟨[.Lop .Omove [src] dst], dst :: rest, dst, [.MV (.R src) (.R dst)], rfl,
            extractsAs_regmove src dst, by simpa using hlen, fun e he => ?_⟩
          obtain ⟨e2, he2, hspec⟩ := useDef_core (args' := dst :: rest) (res' := dst) hdk
            (fun z hz hzd k hk => (hother z hz hzd k hk).1)
            hkilled hd hconf hkill (by rw [hak.1.symm, ← hlen]; rfl) he
          obtain ⟨e3, he3, hren⟩ := track_reg_move env src dst e2
          refine ⟨e2, he2, e3, he3, fun q' hq' => ?_⟩
          obtain ⟨q, hq, hk1, hr1, hl1⟩ := hren q' hq'
          have hq'eq : q' = { q with eloc := ParMoves.ren (.R dst) (.R src) q.eloc } := by
            cases q'; cases q; simp only at hk1 hr1 hl1; subst hk1 hr1 hl1; rfl
          rcases hspec q hq with ⟨z, hz, hzd, l, hl, key, hkey, rfl⟩ | ⟨j, h1, h2, rfl⟩
          · have hdiff := hconf z hz (Ne.symm hzd)
            rw [locOf_some hd, locOf_some hl] at hdiff
            have hren' : ParMoves.ren (.R dst) (.R src) l = l := by
              unfold ParMoves.ren
              split
              · rename_i h; subst h; exact absurd hdiff (by simp [Loc.diff])
              · rfl
            refine ⟨z, hlive z hz hzd, l, hl, key, (hother z hz hzd key hkey).2, ?_⟩
            rw [hq'eq]; simp [eqOf, hren']
          · have hxl : j < xargs.length := hak.1 ▸ h1
            obtain ⟨hmem, hkey⟩ := hak.2 j hxl h1
            cases j with
            | zero =>
                have hl0 : t.coloring.locations[xargs[0]]? = some (.R src) := by
                  have := hloc 0 hxl (by rw [hlen]; exact hxl)
                  simpa using this
                refine ⟨xargs[0], hmem, _, hl0, _, hkey, ?_⟩
                rw [hq'eq, eqOf_regKey]
                simp [ParMoves.ren]
            | succ j =>
                have hj : j < rest.length := by simpa using h2
                have hlj : t.coloring.locations[xargs[j + 1]]? = some (.R rest[j]) := by
                  have := hloc (j + 1) hxl (by rw [hlen]; exact hxl)
                  simpa using this
                have hne : rest[j] ≠ dst := fun h => hnot (h ▸ List.getElem_mem hj)
                refine ⟨xargs[j + 1], hmem, _, hlj, _, hkey, ?_⟩
                rw [hq'eq, eqOf_regKey]
                simp [ParMoves.ren, hne]
      · cases hem
    · cases hem
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hem
    obtain ⟨rfl, -⟩ := hem
    exact ⟨[], args'', dst, [], rfl, extractsAs_nil, hlen, plain⟩

theorem pair_op {ins : RTL.instruction} {b : List LTL.instruction} {op : X86.Op.operation}
    {args : List reg} {res : reg} {mv1 : moves} {args' : List mreg} {res' : mreg} {mv2 : moves}
    {s : RTL.node} (h : pair_instr_block ins b = some (.BSop op args res mv1 args' res' mv2 s)) :
    ins = .Iop op args res s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem not_move_of_pair {b : List LTL.instruction} {op : X86.Op.operation} {args : List reg}
    {res : reg} {s : RTL.node} {sh : block_shape}
    (h : pair_instr_block (.Iop op args res s) b = some sh) (hsh : ∀ a mv, sh ≠ .BSmove a res mv s) :
    X86.Op.is_move_operation op args = none := by
  cases hm : X86.Op.is_move_operation op args with
  | none => rfl
  | some a =>
      exfalso
      unfold X86.Op.is_move_operation at hm
      split at hm
      · simp only [pair_instr_block, classify_operation] at h
        split at h
        · simp only [Option.some.injEq] at h
          exact hsh _ _ h.symm
        · cases h
      · cases hm

theorem pair_Iop_eq {op : X86.Op.operation} {args : List reg} {res : reg} {s : RTL.node}
    (hm : X86.Op.is_move_operation op args = none) (b : List LTL.instruction) :
    pair_instr_block (.Iop op args res s) b = pair_Iop_block op args res s b := by
  simp only [pair_instr_block]
  unfold classify_operation
  split
  · simp [X86.Op.is_move_operation] at hm
  all_goals simp [ShapeMatching.splitlong_false]

theorem is_move_none_length {op : X86.Op.operation} {A B : Type} {l1 : List A} {l2 : List B}
    (h : X86.Op.is_move_operation op l1 = none) (hl : l1.length = l2.length) :
    X86.Op.is_move_operation op l2 = none := by
  unfold X86.Op.is_move_operation at h ⊢
  split at h
  · cases h
  · rename_i hne
    split
    · rename_i a
      cases l1 with
      | nil => simp at hl
      | cons x xs =>
          cases xs with
          | nil => exact (hne x rfl rfl).elim
          | cons _ _ => simp at hl
    · rfl

theorem xtok_op {x : XInstruction} {op : X86.Op.operation} {k : Nat}
    (h : ShapeMatching.xtok x = .op op k) : ∃ xs d, x = .op op xs d ∧ xs.length = k := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem extract_moves_lop (accu : List move) {op : X86.Op.operation} {a : List mreg} {d : mreg}
    {rest : List LTL.instruction} (h : X86.Op.is_move_operation op a = none) :
    extract_moves accu (.Lop op a d :: rest) = (accu.reverse, .Lop op a d :: rest) := by
  simp only [extract_moves, h]; rfl

theorem eq_operation_self (op : X86.Op.operation) : ∃ h, X86.Op.eq_operation op op = .left h :=
  ShapeMatching.sumbool_refl _ rfl

/-- The end annotation passes a final branch. -/
theorem branch_end (N : NodeBlock A n sh) {K : Nat → Nat → List Nat}
    (hK : Trail env A.trace A.origin N.idx N.block.instructions K)
    {xa : List XInstruction} {s : RTL.node} (hsplit : N.block.instructions = xa ++ [.branch s]) :
    Below A.trace (K xa.length) (liveAt A.trace N.idx N.block.instructions xa.length) (A.after n) := by
  have hlen : xa.length < N.block.instructions.length := by rw [hsplit]; simp
  have hpass := hK.pass xa.length hlen s (by simp [hsplit])
  obtain ⟨hl0, hl1⟩ := liveAt_split (t := A.trace) (i := N.idx) (pre := xa) (x := .branch s)
    (rest := [])
  rw [← hsplit] at hl0 hl1
  simp only [List.foldr_nil] at hl0 hl1
  have hend := end_below N hK
  have hlenxs : N.block.instructions.length = xa.length + 1 := by rw [hsplit]; simp
  rw [hlenxs, hl1] at hend
  rw [hl1] at hpass
  rw [hl0]
  simpa [liveBefore] using below_pass hpass (fun z hz => by simpa [liveBefore] using hz) hend

/-- The middle of an operation or load block: the bound at the core instruction, from the end
annotation through the trailing moves and the branch. -/
theorem def_tail (P : Premises cfg context f env) (N : NodeBlock A n sh) {K : Nat → Nat → List Nat}
    (hK : Trail env A.trace A.origin N.idx N.block.instructions K)
    {xa xc : List XInstruction} {core : XInstruction} {s : RTL.node}
    (hsplit : N.block.instructions = xa ++ core :: (xc ++ [.branch s]))
    (hxc : ∀ x ∈ xc, ShapeMatching.xtok x = .mv) {m2 : Nat} {cc : List LTL.instruction} {m3 : Nat}
    (hm2 : allocatedStackWords A.trace.coloring ≤ m2) (hcc : EmitsAll A.trace.coloring xc m2 cc m3) :
    ∃ mvc : List move, ExtractsAs cc mvc ∧ ∃ e1, track_moves env mvc (A.after n) = some e1 ∧
      Below A.trace (K (xa.length + 1)) (liveAt A.trace N.idx N.block.instructions (xa.length + 1)) e1 := by
  have hs2 : N.block.instructions = (xa ++ [core]) ++ xc ++ [.branch s] := by simpa using hsplit
  obtain ⟨mvc, hex, htr⟩ := moves_segment P.moves P.side A.trace_ok env N.block_get N.not_entry hK
    xc (xa ++ [core]) [.branch s] hs2 hxc m2 cc m3 hm2 hcc
  have hs3 : N.block.instructions = (xa ++ core :: xc) ++ [.branch s] := by simpa using hsplit
  have hb1 := branch_end N hK hs3
  obtain ⟨e1, he1, hb⟩ := htr (A.after n) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb1)
  exact ⟨mvc, hex, e1, he1, by simpa using hb⟩

/-- Conflicts and kills at an operation or load defining `d`. -/
theorem def_conflicts {i : Nat} {b : XBlock} (hb : A.trace.function.blocks[i]? = some b)
    {pre post : List XInstruction} {x : XInstruction} (hsplit : b.instructions = pre ++ x :: post)
    {d : Nat} {ms : List mreg}
    (hedges : ∀ L, (d, L) ∈ InterferenceSound.requiredEdges cfg x L ∧
      ∀ m ∈ ms, (machineIndex m, L.erase d) ∈ InterferenceSound.requiredEdges cfg x L) :
    (∀ y ∈ post.foldr (liveBefore A.trace.function) (A.trace.liveness.after[i]?.getD {}), d ≠ y →
        Loc.diff (ColoringSound.locOf A.trace.coloring d) (ColoringSound.locOf A.trace.coloring y)) ∧
      ∀ m ∈ ms, ∀ y ∈ post.foldr (liveBefore A.trace.function) (A.trace.liveness.after[i]?.getD {}),
        y ≠ d → machineIndex m ≠ y → Loc.diff (.R m) (ColoringSound.locOf A.trace.coloring y) := by
  refine ⟨fun y hy hne => TraceConflicts.trace_conflicts A.trace_ok i b hb pre x post hsplit _
    (hedges _).1 y hy hne, fun m hm y hy hyd hmy => ?_⟩
  exact TraceConflicts.trace_killed A.trace_ok i b hb pre x post hsplit m _ ((hedges _).2 m hm) y
    (mem_erase'.2 ⟨hyd, hy⟩) hmy

theorem live_op {f' : XFunction} {L' : IndexSet} {xargs : List Nat} {d z : Nat}
    (hz : z ∈ L') (hzd : z ≠ d) : z ∈ liveBefore f' (.op o xargs d) L' := by
  simp only [liveBefore]
  split
  · exact (mem_addUses _ _ _).2 (.inl (mem_erase'.2 ⟨hzd, hz⟩))
  · exact hz

theorem live_load {f' : XFunction} {L' : IndexSet} {xargs : List Nat} {d z : Nat}
    (hz : z ∈ L') (hzd : z ≠ d) : z ∈ liveBefore f' (.load chunk addr xargs d) L' := by
  simp only [liveBefore]
  split
  · exact (mem_addUses _ _ _).2 (.inl (mem_erase'.2 ⟨hzd, hz⟩))
  · exact hz

/-- A block whose tokens are moves then a branch defines nothing. -/
theorem no_def_of_tok {xs : List XInstruction} {ms : List ShapeMatching.Tok} {s : RTL.node}
    (hms : ShapeMatching.AllMv ms) (htok : xs.map ShapeMatching.xtok = ms ++ [.branch s]) :
    xs.any isDefInstr = false := by
  rw [List.any_eq_false]
  intro x hx hd
  have hm : ShapeMatching.xtok x ∈ ms ++ [.branch s] := htok ▸ List.mem_map_of_mem hx
  rcases List.mem_append.1 hm with h | h
  · have := hms _ h
    cases x <;> simp_all [isDefInstr, ShapeMatching.xtok]
  · simp only [List.mem_singleton] at h
    cases x <;> simp_all [isDefInstr, ShapeMatching.xtok]

/-- The end of a dead block: the result register is unconstrained, and the bound passes the
branch. -/
theorem dead_core (N : NodeBlock A n sh) {K : Nat → Nat → List Nat}
    (hK : KeyTrace env A.trace A.origin f.fn_sig N.ins N.idx N.block.instructions K)
    {xa : List XInstruction} {s : RTL.node} (hsplit : N.block.instructions = xa ++ [.branch s])
    {res : reg} (hres : deadResult N.ins N.block.instructions = some res) :
    reg_unconstrained res (A.after n) = true ∧
      Below A.trace (K xa.length) (liveAt A.trace N.idx N.block.instructions xa.length) (A.after n) := by
  obtain ⟨hend, hlb, hbr⟩ := last_setup N hK hsplit
  simp only [LocalKeys] at hbr
  refine ⟨reg_unconstrained_ok _ _ fun q hq => ?_, ?_⟩
  · obtain ⟨z, hz, l, -, key, hkey, rfl⟩ := hend q hq
    have hlen : N.block.instructions.length = xa.length + 1 := by rw [hsplit]; simp
    exact hK.dead res hres z hz key (by rw [hlen]; exact hkey)
  · rw [hlb]
    simpa [liveBefore] using below_pass hbr (fun z hz => by simpa [liveBefore] using hz) hend

/-- An operation block whose operation survived. -/
theorem op_live (P : Premises cfg context f env) (N : NodeBlock A n sh) {op : X86.Op.operation}
    {args : List reg} {res : reg} {s : RTL.node} (hins : N.ins = .Iop op args res s)
    (hcov : X86.Op.is_move_operation op args = none) {K : Nat → Nat → List Nat}
    (hK : KeyTrace env A.trace A.origin f.fn_sig N.ins N.idx N.block.instructions K)
    {ms ms' : List ShapeMatching.Tok} (hms : ShapeMatching.AllMv ms) (hms' : ShapeMatching.AllMv ms')
    (htok : N.block.instructions.map ShapeMatching.xtok =
      ms ++ .op op args.length :: ms' ++ [.branch s]) :
    ∃ mv1 args' res' mv2, sh = .BSop op args res mv1 args' res' mv2 s ∧
      ShapeObligations.TransferOK cfg f env sh (A.after n) (A.before n) := by
  have hpair := N.pair
  rw [hins, pair_Iop_eq hcov] at hpair
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, hmid, heb, hext, htr⟩ := prefix_moves P N hK.trail hms
    (Q := .op op args.length :: (ms' ++ [.branch s])) (by simpa using htok)
  obtain ⟨core, xr, rfl, hcore, hxr⟩ : ∃ core xr, xb = core :: xr ∧
      ShapeMatching.xtok core = .op op args.length ∧ xr.map ShapeMatching.xtok = ms' ++ [.branch s] := by
    rcases xb with _ | ⟨core, xr⟩
    · simp at hbtok
    · simp only [List.map_cons, List.cons.injEq] at hbtok
      exact ⟨core, xr, rfl, hbtok.1, hbtok.2⟩
  obtain ⟨xc, xbr, rfl, hxc, hbr⟩ := map_xtok_split hxr
  obtain ⟨y, rfl, hy⟩ := single_of_map hbr
  rw [xtok_branch hy] at hsplit heb
  obtain ⟨xargs, d, rfl, hxlen⟩ := xtok_op hcore
  -- emission
  cases heb with
  | cons _ _ _ m2 _ ccore crest hecore herest =>
  obtain ⟨m3, cc, cbr, hcc, hcbr, hcrest⟩ := EntryBlockProof.emitsAll_append herest
  rw [emits_branch hcbr] at hcrest
  subst hcrest
  have hm2 : allocatedStackWords A.trace.coloring ≤ m2 :=
    Nat.le_trans hmid (EntryBlockProof.emitInstruction_slot _ _ _ _ hecore)
  -- the key relation and conflicts at the operation
  obtain ⟨hl0, hl1, hstep⟩ := pos_step hK hsplit
  rw [hins] at hstep
  simp only [LocalKeys] at hstep
  obtain ⟨hconf, hkill⟩ := def_conflicts N.block_get hsplit (ms := destroyed_by_op op) (d := d)
    (fun L => ⟨by simp [InterferenceSound.requiredEdges], fun m hm => by
      simp [InterferenceSound.requiredEdges]; exact .inr ⟨m, hm, rfl⟩⟩)
  obtain ⟨c2, a', dst, mv2a, rfl, hex2, ha'len, hcore'⟩ := op_core_step env hstep hconf hkill
    (fun z hz hzd => live_op hz hzd)
    hecore
  obtain ⟨mvc, hexc, e1, he1, hb1⟩ := def_tail P N hK.trail hsplit
    (allMv_of_map hxc hms') hm2 hcc
  -- the pairing
  have hnm : X86.Op.is_move_operation op a' = none :=
    is_move_none_length hcov (by rw [ha'len, hxlen])
  simp only [pair_Iop_block, (hext []).1, List.append_nil, List.append_assoc, List.cons_append,
    (hex2 _ _).1, extract_moves_lop _ hnm, (hexc [] _).1, extract_branch,
    ShapeMatching.check_succ_branch, Bool.and_true] at hpair
  obtain ⟨_, hop⟩ := eq_operation_self op
  simp only [hop] at hpair
  simp only [List.nil_append, (hexc [] _).1, List.append_nil, extract_branch, check_succ_self,
    Bool.and_true] at hpair
  split at hpair
  case isFalse hne => exact absurd rfl hne
  simp only [Option.some.injEq] at hpair
  subst hpair
  refine ⟨_, _, _, _, rfl, ?_⟩
  obtain ⟨e2, he2, e3, he3, hb3⟩ := hcore' e1 (by rw [← hl1]; exact hb1)
  obtain ⟨e4, he4, hle⟩ := htr e3 (by rw [hl0]; exact hb3)
  refine ⟨e4, ?_, hle⟩
  simp only [transfer_aux, he1, he2, List.reverse_append, List.reverse_reverse, List.append_nil,
    track_moves_append, he3]
  exact he4

/-- An operation block whose operation was removed. -/
theorem op_dead (P : Premises cfg context f env) (N : NodeBlock A n sh) {op : X86.Op.operation}
    {args : List reg} {res : reg} {s : RTL.node} (hins : N.ins = .Iop op args res s)
    (hcov : X86.Op.is_move_operation op args = none) {K : Nat → Nat → List Nat}
    (hK : KeyTrace env A.trace A.origin f.fn_sig N.ins N.idx N.block.instructions K)
    {ms : List ShapeMatching.Tok} (hms : ShapeMatching.AllMv ms)
    (htok : N.block.instructions.map ShapeMatching.xtok = ms ++ [.branch s]) :
    ∃ mv, sh = .BSopdead op args res mv s ∧
      ShapeObligations.TransferOK cfg f env sh (A.after n) (A.before n) := by
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, -, heb, hext, htr⟩ := prefix_moves P N hK.trail hms htok
  obtain ⟨y, rfl, hy⟩ := single_of_map hbtok
  rw [xtok_branch hy] at heb hsplit
  rw [emits_branch heb] at hext
  have hpair := N.pair
  rw [hins, pair_Iop_eq hcov] at hpair
  simp only [pair_Iop_block, (hext []).1, List.append_nil, extract_branch, check_succ_self,
    ↓reduceIte, Option.some.injEq] at hpair
  subst hpair
  refine ⟨_, rfl, ?_⟩
  have hres : deadResult N.ins N.block.instructions = some res := by
    rw [hins]; simp [deadResult, no_def_of_tok hms htok]
  obtain ⟨hu, hb⟩ := dead_core N hK hsplit hres
  obtain ⟨e', he', hle⟩ := htr _ hb
  exact ⟨e', by simp only [transfer_aux, hu, ↓reduceIte, List.reverse_reverse]; exact he', hle⟩

/-- **Operation blocks.** -/
theorem op_ok (P : Premises cfg context f env) {op : X86.Op.operation} {args : List reg}
    {res : reg} {mv1 : moves} {args' : List mreg} {res' : mreg} {mv2 : moves} {s : RTL.node}
    (hsh : A.code n = some (.BSop op args res mv1 args' res' mv2 s)) :
    ShapeObligations.TransferOK cfg f env (.BSop op args res mv1 args' res' mv2 s) (A.after n)
      (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Iop op args res s := pair_op N.pair
  have hcov : X86.Op.is_move_operation op args = none :=
    not_move_of_pair (hins ▸ N.pair) (fun _ _ h => by cases h)
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; exact hcov)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, ms', hms, hms', htok | htok⟩ := ht
  · obtain ⟨_, h, -⟩ := op_dead P N hins hcov hK (ShapeMatching.allMv_append.2 ⟨hms, hms'⟩) htok
    cases h
  · obtain ⟨_, _, _, _, -, h⟩ := op_live P N hins hcov hK hms hms' htok
    exact h

theorem pair_opdead {ins : RTL.instruction} {b : List LTL.instruction} {op : X86.Op.operation}
    {args : List reg} {res : reg} {mv : moves} {s : RTL.node}
    (h : pair_instr_block ins b = some (.BSopdead op args res mv s)) :
    ins = .Iop op args res s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

/-- **Dead operation blocks.** -/
theorem opdead_ok (P : Premises cfg context f env) {op : X86.Op.operation} {args : List reg}
    {res : reg} {mv : moves} {s : RTL.node} (hsh : A.code n = some (.BSopdead op args res mv s)) :
    ShapeObligations.TransferOK cfg f env (.BSopdead op args res mv s) (A.after n) (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Iop op args res s := pair_opdead N.pair
  have hcov : X86.Op.is_move_operation op args = none :=
    not_move_of_pair (hins ▸ N.pair) (fun _ _ h => by cases h)
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; exact hcov)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, ms', hms, hms', htok | htok⟩ := ht
  · obtain ⟨_, -, h⟩ := op_dead P N hins hcov hK (ShapeMatching.allMv_append.2 ⟨hms, hms'⟩) htok
    exact h
  · obtain ⟨_, _, _, _, h, -⟩ := op_live P N hins hcov hK hms hms' htok
    cases h


theorem pair_load {ins : RTL.instruction} {b : List LTL.instruction} {chunk : memory_chunk}
    {addr : X86.Op.addressing} {args : List reg} {dst : reg} {mv1 : moves} {args' : List mreg}
    {dst' : mreg} {mv2 : moves} {s : RTL.node}
    (h : pair_instr_block ins b = some (.BSload chunk addr args dst mv1 args' dst' mv2 s)) :
    ins = .Iload chunk addr args dst s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_load {x : XInstruction} {chunk : memory_chunk} {addr : X86.Op.addressing}
    (h : ShapeMatching.xtok x = .load chunk addr) : ∃ xs d, x = .load chunk addr xs d := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem allocatedRegister_loc {c : Coloring} {d : Nat} {r : mreg}
    (h : allocatedRegister c d = .ok r) : c.locations[d]? = some (.R r) := by
  have h1 : [d].mapM (allocatedRegister c) = .ok [r] := by
    simp [List.mapM_cons, h, bind, Except.bind, pure, Except.pure]
  simpa using (mapM_allocatedRegister h1).2 0 (by simp) (by simp)

/-- A load block whose load survived. -/
theorem load_live (P : Premises cfg context f env) (N : NodeBlock A n sh) {chunk : memory_chunk}
    {addr : X86.Op.addressing} {args : List reg} {dst : reg} {s : RTL.node}
    (hins : N.ins = .Iload chunk addr args dst s) {K : Nat → Nat → List Nat}
    (hK : KeyTrace env A.trace A.origin f.fn_sig N.ins N.idx N.block.instructions K)
    {ms ms' : List ShapeMatching.Tok} (hms : ShapeMatching.AllMv ms) (hms' : ShapeMatching.AllMv ms')
    (htok : N.block.instructions.map ShapeMatching.xtok =
      ms ++ .load chunk addr :: ms' ++ [.branch s]) :
    ∃ mv1 args' dst' mv2, sh = .BSload chunk addr args dst mv1 args' dst' mv2 s ∧
      ShapeObligations.TransferOK cfg f env sh (A.after n) (A.before n) := by
  have hpair := N.pair
  rw [hins] at hpair
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, hmid, heb, hext, htr⟩ := prefix_moves P N hK.trail hms
    (Q := .load chunk addr :: (ms' ++ [.branch s])) (by simpa using htok)
  obtain ⟨core, xr, rfl, hcore, hxr⟩ : ∃ core xr, xb = core :: xr ∧
      ShapeMatching.xtok core = .load chunk addr ∧ xr.map ShapeMatching.xtok = ms' ++ [.branch s] := by
    rcases xb with _ | ⟨core, xr⟩
    · simp at hbtok
    · simp only [List.map_cons, List.cons.injEq] at hbtok
      exact ⟨core, xr, rfl, hbtok.1, hbtok.2⟩
  obtain ⟨xc, xbr, rfl, hxc, hbr⟩ := map_xtok_split hxr
  obtain ⟨y, rfl, hy⟩ := single_of_map hbr
  rw [xtok_branch hy] at hsplit heb
  obtain ⟨xargs, d, rfl⟩ := xtok_load hcore
  cases heb with
  | cons _ _ _ m2 _ ccore crest hecore herest =>
  obtain ⟨m3, cc, cbr, hcc, hcbr, hcrest⟩ := EntryBlockProof.emitsAll_append herest
  rw [emits_branch hcbr] at hcrest
  subst hcrest
  have hm2 : allocatedStackWords A.trace.coloring ≤ m2 :=
    Nat.le_trans hmid (EntryBlockProof.emitInstruction_slot _ _ _ _ hecore)
  have he := hecore
  simp only [emitInstruction, bind, Except.bind] at he
  split at he
  · cases he
  rename_i a' ha'
  split at he
  · cases he
  rename_i r hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  obtain ⟨hlen, hloc⟩ := mapM_allocatedRegister ha'
  obtain ⟨hl0, hl1, hstep⟩ := pos_step hK hsplit
  rw [hins] at hstep
  simp only [LocalKeys] at hstep
  obtain ⟨hconf, hkill⟩ := def_conflicts N.block_get hsplit (ms := destroyed_by_load chunk addr)
    (d := d) (fun L => ⟨by simp [InterferenceSound.requiredEdges], fun m hm => by
      simp [InterferenceSound.requiredEdges]; exact .inr ⟨m, hm, rfl⟩⟩)
  obtain ⟨mvc, hexc, e1, he1, hb1⟩ := def_tail P N hK.trail hsplit
    (allMv_of_map hxc hms') hm2 hcc
  -- the pairing
  simp only [pair_instr_block, (hext []).1, List.append_nil, List.cons_append, extract_moves,
    List.reverse_reverse, ShapeMatching.splitlong_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte] at hpair
  obtain ⟨_, hc⟩ := ShapeMatching.sumbool_refl (chunk_eq chunk chunk) rfl
  obtain ⟨_, ha⟩ := ShapeMatching.sumbool_refl (X86.Op.eq_addressing addr addr) rfl
  simp only [hc, ha] at hpair
  simp only [List.nil_append, (hexc [] _).1, List.append_nil, extract_branch, check_succ_self] at hpair
  split at hpair
  case isFalse hne => exact absurd rfl hne
  simp only [Option.some.injEq] at hpair
  subst hpair
  refine ⟨_, _, _, _, rfl, ?_⟩
  obtain ⟨e2, he2, hb2⟩ := useDef_step hstep (allocatedRegister_loc hr) hconf hkill
    (fun z hz hzd => live_load hz hzd) hlen hloc (by rw [← hl1]; exact hb1)
  obtain ⟨e4, he4, hle⟩ := htr e2 (by rw [hl0]; exact hb2)
  refine ⟨e4, ?_, hle⟩
  simp only [transfer_aux, List.append_nil, List.reverse_reverse, he1, he2]
  exact he4

/-- A load block whose load was removed. -/
theorem load_dead (P : Premises cfg context f env) (N : NodeBlock A n sh) {chunk : memory_chunk}
    {addr : X86.Op.addressing} {args : List reg} {dst : reg} {s : RTL.node}
    (hins : N.ins = .Iload chunk addr args dst s) {K : Nat → Nat → List Nat}
    (hK : KeyTrace env A.trace A.origin f.fn_sig N.ins N.idx N.block.instructions K)
    {ms : List ShapeMatching.Tok} (hms : ShapeMatching.AllMv ms)
    (htok : N.block.instructions.map ShapeMatching.xtok = ms ++ [.branch s]) :
    ∃ mv, sh = .BSloaddead chunk addr args dst mv s ∧
      ShapeObligations.TransferOK cfg f env sh (A.after n) (A.before n) := by
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, -, heb, hext, htr⟩ := prefix_moves P N hK.trail hms htok
  obtain ⟨y, rfl, hy⟩ := single_of_map hbtok
  rw [xtok_branch hy] at heb hsplit
  rw [emits_branch heb] at hext
  have hpair := N.pair
  rw [hins] at hpair
  simp only [pair_instr_block, (hext []).1, List.append_nil, extract_branch, check_succ_self,
    ↓reduceIte, Option.some.injEq] at hpair
  subst hpair
  refine ⟨_, rfl, ?_⟩
  have hres : deadResult N.ins N.block.instructions = some dst := by
    rw [hins]; simp [deadResult, no_def_of_tok hms htok]
  obtain ⟨hu, hb⟩ := dead_core N hK hsplit hres
  obtain ⟨e', he', hle⟩ := htr _ hb
  exact ⟨e', by simp only [transfer_aux, hu, ↓reduceIte, List.reverse_reverse]; exact he', hle⟩

/-- **Load blocks.** -/
theorem load_ok (P : Premises cfg context f env) {chunk : memory_chunk} {addr : X86.Op.addressing}
    {args : List reg} {dst : reg} {mv1 : moves} {args' : List mreg} {dst' : mreg} {mv2 : moves}
    {s : RTL.node} (hsh : A.code n = some (.BSload chunk addr args dst mv1 args' dst' mv2 s)) :
    ShapeObligations.TransferOK cfg f env (.BSload chunk addr args dst mv1 args' dst' mv2 s)
      (A.after n) (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Iload chunk addr args dst s := pair_load N.pair
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, ms', hms, hms', htok | htok⟩ := ht
  · obtain ⟨_, h, -⟩ := load_dead P N hins hK (ShapeMatching.allMv_append.2 ⟨hms, hms'⟩) htok
    cases h
  · obtain ⟨_, _, _, _, -, h⟩ := load_live P N hins hK hms hms' htok
    exact h

theorem pair_loaddead {ins : RTL.instruction} {b : List LTL.instruction} {chunk : memory_chunk}
    {addr : X86.Op.addressing} {args : List reg} {dst : reg} {mv : moves} {s : RTL.node}
    (h : pair_instr_block ins b = some (.BSloaddead chunk addr args dst mv s)) :
    ins = .Iload chunk addr args dst s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

/-- **Dead load blocks.** -/
theorem loaddead_ok (P : Premises cfg context f env) {chunk : memory_chunk}
    {addr : X86.Op.addressing} {args : List reg} {dst : reg} {mv : moves} {s : RTL.node}
    (hsh : A.code n = some (.BSloaddead chunk addr args dst mv s)) :
    ShapeObligations.TransferOK cfg f env (.BSloaddead chunk addr args dst mv s) (A.after n)
      (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Iload chunk addr args dst s := pair_loaddead N.pair
  obtain ⟨K, hK⟩ := keyTrace P N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, ms', hms, hms', htok | htok⟩ := ht
  · obtain ⟨_, -, h⟩ := load_dead P N hins hK (ShapeMatching.allMv_append.2 ⟨hms, hms'⟩) htok
    exact h
  · obtain ⟨_, _, _, _, h, -⟩ := load_live P N hins hK hms hms' htok
    cases h

/-! ## Calls and tail calls -/

theorem callSites (N : NodeBlock A n sh) :
    ∀ x ∈ N.block.instructions, CallPremises.CallFixed cfg A.trace.function x :=
  CallSitesProof.callSites cfg context f A.trace A.trace_ok N.block (mem_of_get N.block_get)

/-- A fixed variable of the final round is colored with its fixed location. -/
theorem fixed_loc {t : Trace} (ht : allocateTrace cfg context f = .ok t) {x : Nat} {l : loc}
    (hx : x < t.function.variables.size) (hf : (variableInfo t.function x).fixed = some l) :
    t.coloring.locations[x]? = some l := by
  obtain ⟨hsz, -, -, hkept⟩ := TraceConflicts.trace_coloring_of ht
    (SlotSeparation.trace_slotEdgesSeparated ht)
  have hlt : x < t.coloring.locations.size := hsz ▸ hx
  have := hkept x l hlt hf
  simp only [ColoringSound.locOf, Array.getElem?_eq_getElem hlt] at this ⊢
  exact congrArg some this

/-- A machine-register variable of the final round is colored with its register. -/
theorem machine_loc {t : Trace} (ht : allocateTrace cfg context f = .ok t) (m : mreg) :
    t.coloring.locations[machineIndex m]? = some (.R m) := by
  obtain ⟨hsz, -, hfix, -⟩ := TraceConflicts.trace_coloring_of ht
    (SlotSeparation.trace_slotEdgesSeparated ht)
  have hlt : machineIndex m < t.coloring.locations.size := hsz ▸ ((XTLFixed.trace_fixedV ht).2 m).1
  have := hfix m hlt
  simp only [ColoringSound.locOf, Array.getElem?_eq_getElem hlt] at this ⊢
  exact congrArg some this

theorem argLocs_of {t : Trace} (ht : allocateTrace cfg context f = .ok t) {sg : signature}
    {locs : List Nat} (h : CallPremises.ArgsFixed cfg t.function sg locs) :
    CallPremises.ArgLocs cfg t sg locs := by
  refine ⟨h.1, h.2.1, fun j h1 h2 => ?_⟩
  obtain ⟨hlt, l, hl, hf⟩ := h.2.2 j h1 h2
  exact ⟨l, hl, fixed_loc ht hlt hf⟩

theorem tailcall_is_possible_of {cfg : CompilerConfig} {sg : signature}
    (h : Conventions.tailcall_possible cfg sg) : Conventions.tailcall_is_possible cfg sg = true := by
  unfold Conventions.tailcall_is_possible
  refine (Foundation.Logic.Rocq.Coq.Lists.List.forallb_forall _ _).mpr fun l hl => ?_
  have := h l hl
  cases l <;> simp_all

theorem callKeys (C : CallPremises.CallKeys cfg context f env) (N : NodeBlock A n sh)
    (hc : CallPremises.CallLike N.ins) :
    ∃ K, Trail env A.trace A.origin N.idx N.block.instructions K ∧
      ∀ p (hp : p < N.block.instructions.length),
        CallPremises.CallCore cfg env A.trace N.ins N.block.instructions[p] (K p) (K (p + 1))
          (liveAt A.trace N.idx N.block.instructions (p + 1))
          (liveAt A.trace N.idx N.block.instructions p) :=
  C A.trace A.origin A.trace_ok A.origin_ok N.idx N.block N.block_get N.not_entry N.ins
    (by rw [N.source]; exact N.ins_get) hc

theorem pair_tailcall {ins : RTL.instruction} {b : List LTL.instruction} {sg : signature}
    {ros : Sum reg ident} {args : List reg} {mv : moves} {ros' : Sum mreg ident}
    (h : pair_instr_block ins b = some (.BStailcall sg ros args mv ros')) :
    ins = .Itailcall sg ros args := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_tailcall {x : XInstruction} {sg : signature}
    (h : ShapeMatching.xtok x = .tailcall sg) : ∃ tgt locs, x = .tailcall sg tgt locs := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem core_at {K : Nat → Nat → List Nat} {xs : List XInstruction} {xa : List XInstruction}
    {y : XInstruction} {rest : List XInstruction} (hsplit : xs = xa ++ y :: rest)
    {R : XInstruction → (Nat → List Nat) → (Nat → List Nat) → IndexSet → IndexSet → Prop}
    {L : Nat → IndexSet}
    (hcore : ∀ p (hp : p < xs.length), R xs[p] (K p) (K (p + 1)) (L (p + 1)) (L p)) :
    R y (K xa.length) (K (xa.length + 1)) (L (xa.length + 1)) (L xa.length) := by
  have hp : xa.length < xs.length := by rw [hsplit]; simp
  have := hcore xa.length hp
  have hy : xs[xa.length] = y := by simp [hsplit]
  rwa [hy] at this

theorem callee_cases {cfg : CompilerConfig} {m : mreg}
    (h : X86.Conventions1.is_callee_save cfg m = true) :
    m ∈ integerRemaining ∨ (X86_64.Archi.win64 cfg = true ∧
      m ∈ [.SI, .DI, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15]) := by
  cases m <;> simp_all [X86.Conventions1.is_callee_save, integerRemaining, X86_64.Archi.ptr64]

/-- **Tail-call blocks.** -/
theorem tailcall_ok (P : Premises cfg context f env) (C : CallPremises.CallKeys cfg context f env)
    (hwt : RTLtyping.wt_function cfg f env)
    (hwin : X86_64.Archi.win64 cfg = false)
    {sg : signature} {ros : Sum reg ident} {args : List reg} {mv1 : moves}
    {ros' : Sum mreg ident} (hsh : A.code n = some (.BStailcall sg ros args mv1 ros')) :
    ShapeObligations.TransferOK cfg f env (.BStailcall sg ros args mv1 ros') (A.after n)
      (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Itailcall sg ros args := pair_tailcall N.pair
  obtain ⟨K, hT, hcore⟩ := callKeys C N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, hms, htok⟩ := ht
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, -, heb, hext, htr⟩ := prefix_moves P N hT hms htok
  obtain ⟨y, rfl, hy⟩ := single_of_map hbtok
  obtain ⟨tgt, locs, rfl⟩ := xtok_tailcall hy
  have he := emits_one heb
  simp only [emitInstruction, bind, Except.bind] at he
  split at he
  · cases he
  rename_i tgt' htgt
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have hc := core_at (rest := []) hsplit hcore
  rw [hins] at hc
  simp only [CallPremises.CallCore] at hc
  obtain ⟨hak, htk⟩ := hc
  have haf : CallPremises.CallFixed cfg A.trace.function (.tailcall sg tgt locs) :=
    callSites N _ (by rw [hsplit]; simp)
  have hal := argLocs_of A.trace_ok haf
  have hwi := hwt.wt_instrs _ _ N.ins_get
  rw [hins] at hwi
  obtain ⟨hposs, hres⟩ : Conventions.tailcall_is_possible cfg sg = true ∧
      sg.sig_res = f.fn_sig.sig_res := by
    cases hwi with
    | wt_Itailcall _ _ _ _ _ hres hpossible => exact ⟨tailcall_is_possible_of hpossible, hres⟩
  have hpair := N.pair
  rw [hins] at hpair
  simp only [pair_instr_block, (hext []).2, List.append_nil, extract_moves_ext] at hpair
  obtain ⟨_, hsg⟩ := ShapeMatching.sumbool_refl (signature_eq sg sg) rfl
  simp only [hsg] at hpair
  split at hpair
  case isFalse hne => exact absurd rfl hne
  simp only [Option.some.injEq] at hpair
  injection hpair with _ _ _ hmv hros
  subst hmv hros
  have hrc : ros_compatible_tailcall cfg tgt' = true := by
    cases tgt with
    | inl v =>
        simp only [allocatedTarget, bind, Except.bind, pure, Except.pure] at htgt
        split at htgt
        · cases htgt
        rename_i r' hr'
        cases htgt
        have hl := allocatedRegister_loc' hr'
        have hnf := TailTargetsProof.tailTargets cfg context f A.trace A.trace_ok N.block
          (mem_of_get N.block_get) sg v locs
          (by rw [hsplit]; simp)
        simp only [ros_compatible_tailcall, Bool.not_eq_true']
        cases hcs : X86.Conventions1.is_callee_save cfg r' with
        | false => rfl
        | true =>
          exfalso
          rcases callee_cases hcs with hrem | ⟨hw, hmem⟩
          · have := TraceConflicts.trace_killed A.trace_ok N.idx N.block N.block_get xa _ [] hsplit r'
              (setOfList [v]) (by
                simp only [InterferenceSound.requiredEdges, targetUses]
                exact List.mem_map.2 ⟨r', List.mem_cons_of_mem _ hrem, rfl⟩) v
              ((mem_setOfList _ _).2 (by simp)) (Ne.symm (hnf r' hrem))
            rw [locOf_some hl] at this
            exact this rfl
          · rw [hwin] at hw; cases hw
    | inr id =>
        simp only [allocatedTarget, pure, Except.pure] at htgt
        cases htgt; rfl
  obtain ⟨e1, he1, hb1⟩ := ros_step htk htgt (below_empty A.trace _ _)
  obtain ⟨e2, he2, hb2⟩ := conv_args_step hak hal hb1
  obtain ⟨e3, he3, hle⟩ := htr e2 hb2
  refine ⟨e3, ?_, hle⟩
  simp only [transfer_aux, hposs, hres, hrc, decide_true, Bool.and_self, ↓reduceIte, he1, he2,
    List.reverse_reverse]
  exact he3

theorem pair_call {ins : RTL.instruction} {b : List LTL.instruction} {sg : signature}
    {ros : Sum reg ident} {args : List reg} {res : reg} {mv1 : moves} {ros' : Sum mreg ident}
    {mv2 : moves} {s : RTL.node}
    (h : pair_instr_block ins b = some (.BScall sg ros args res mv1 ros' mv2 s)) :
    ins = .Icall sg ros args res s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_call {x : XInstruction} {sg : signature}
    (h : ShapeMatching.xtok x = .call sg) : ∃ tgt locs results, x = .call sg tgt locs results := by
  cases x <;> simp_all [ShapeMatching.xtok]

theorem result_destroyed {cfg : CompilerConfig} {sg : signature} {m : mreg}
    (h : X86.Conventions1.loc_result sg = .One m) : m ∈ X86.Conventions1.destroyed_at_call cfg := by
  have hc := X86.Conventions1.loc_result_caller_save cfg sg
  rw [h] at hc
  simp only [forall_rpair] at hc
  simp [X86.Conventions1.destroyed_at_call, List.mem_filter, X86.Machregs.all_mregs_complete m, hc]

/-- **Call blocks.** -/
theorem call_ok (P : Premises cfg context f env) (C : CallPremises.CallKeys cfg context f env)
    {sg : signature} {ros : Sum reg ident} {args : List reg} {res : reg} {mv1 : moves}
    {ros' : Sum mreg ident} {mv2 : moves} {s : RTL.node}
    (hsh : A.code n = some (.BScall sg ros args res mv1 ros' mv2 s)) :
    ShapeObligations.TransferOK cfg f env (.BScall sg ros args res mv1 ros' mv2 s) (A.after n)
      (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Icall sg ros args res s := pair_call N.pair
  obtain ⟨K, hT, hcore⟩ := callKeys C N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, ms', hms, hms', htok⟩ := ht
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, hmid, heb, hext, htr⟩ := prefix_moves P N hT hms
    (Q := .call sg :: (ms' ++ [.branch s])) (by simpa using htok)
  obtain ⟨core, xr, rfl, hcoret, hxr⟩ : ∃ core xr, xb = core :: xr ∧
      ShapeMatching.xtok core = .call sg ∧ xr.map ShapeMatching.xtok = ms' ++ [.branch s] := by
    rcases xb with _ | ⟨core, xr⟩
    · simp at hbtok
    · simp only [List.map_cons, List.cons.injEq] at hbtok
      exact ⟨core, xr, rfl, hbtok.1, hbtok.2⟩
  obtain ⟨xc, xbr, rfl, hxc, hbr⟩ := map_xtok_split hxr
  obtain ⟨y, rfl, hy⟩ := single_of_map hbr
  rw [xtok_branch hy] at hsplit heb
  obtain ⟨tgt, locs, results, rfl⟩ := xtok_call hcoret
  cases heb with
  | cons _ _ _ m2 _ ccore crest hecore herest =>
  obtain ⟨m3, cc, cbr, hcc, hcbr, hcrest⟩ := EntryBlockProof.emitsAll_append herest
  rw [emits_branch hcbr] at hcrest
  subst hcrest
  have hm2 : allocatedStackWords A.trace.coloring ≤ m2 :=
    Nat.le_trans hmid (EntryBlockProof.emitInstruction_slot _ _ _ _ hecore)
  have he := hecore
  simp only [emitInstruction, bind, Except.bind] at he
  split at he
  · cases he
  rename_i tgt' htgt
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  -- the key relation at the call
  have hc := core_at hsplit hcore
  rw [hins] at hc
  simp only [CallPremises.CallCore] at hc
  obtain ⟨r, rfl, hdk, hout, htk⟩ := hc
  obtain ⟨⟨m, hres, hrm0⟩, haf⟩ : CallPremises.CallFixed cfg A.trace.function
      (.call sg tgt locs [r]) := callSites N _ (by rw [hsplit]; simp)
  have hrm : r = machineIndex m := by simpa using hrm0
  have hloc : A.trace.coloring.locations[r]? = some (.R m) := hrm ▸ machine_loc A.trace_ok m
  have hal := argLocs_of A.trace_ok haf
  obtain ⟨hl0, hl1⟩ := liveAt_split (t := A.trace) (i := N.idx) (pre := xa)
    (x := .call sg tgt locs [r]) (rest := xc ++ [.branch s])
  rw [← hsplit] at hl0 hl1
  have hkill : ∀ m' ∈ X86.Conventions1.destroyed_at_call cfg,
      ∀ y ∈ liveAt A.trace N.idx N.block.instructions (xa.length + 1), y ≠ r →
        machineIndex m' ≠ y → Loc.diff (.R m') (ColoringSound.locOf A.trace.coloring y) := by
    intro m' hm' y hy hyr hmy
    rw [hl1] at hy
    exact TraceConflicts.trace_killed A.trace_ok N.idx N.block N.block_get xa _ _ hsplit m'
      (setRemove [r] _) (by simp only [InterferenceSound.requiredEdges]; exact List.mem_map.2 ⟨m', hm', rfl⟩) y
      ((mem_setRemove _ _ _).2 ⟨hy, by simpa using hyr⟩) hmy
  have hlive : ∀ z ∈ liveAt A.trace N.idx N.block.instructions (xa.length + 1), z ≠ r →
      z ∈ liveAt A.trace N.idx N.block.instructions xa.length := by
    intro z hz hzr
    rw [hl0]; rw [hl1] at hz
    simp only [liveBefore]
    exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hz, by simpa using hzr⟩))
  obtain ⟨mvc, hexc, e1, he1, hb1⟩ := def_tail P N hT hsplit
    (allMv_of_map hxc hms') hm2 hcc
  obtain ⟨e2, he2, hg2, hb2⟩ := call_step hdk hout hloc hrm (result_destroyed hres) hkill hlive hb1
  obtain ⟨e3, he3, hb3⟩ := ros_step htk htgt hb2
  obtain ⟨e4, he4, hb4⟩ := conv_args_step hdk.2.2.1 hal hb3
  obtain ⟨e5, he5, hle⟩ := htr e4 hb4
  -- the pairing
  have hpair := N.pair
  rw [hins] at hpair
  simp only [pair_instr_block, (hext []).2, List.append_nil, List.cons_append, List.nil_append,
    extract_moves_ext, (hexc [] _).2] at hpair
  obtain ⟨_, hsg⟩ := ShapeMatching.sumbool_refl (signature_eq sg sg) rfl
  simp only [hsg, check_succ_self] at hpair
  split at hpair
  case isFalse hne => exact absurd rfl hne
  simp only [Option.some.injEq] at hpair
  injection hpair with _ _ _ _ hmv1 hros hmv2
  subst hmv1 hros hmv2
  refine ⟨e5, ?_, hle⟩
  simp only [callResultGuard, hres] at hg2
  simp only [transfer_aux, hres, List.append_nil, List.reverse_reverse, he1, he2, hg2,
    ↓reduceIte, he3, he4]
  exact he5

theorem pair_builtin {ins : RTL.instruction} {b : List LTL.instruction} {ef : external_function}
    {args : List (builtin_arg reg)} {res : builtin_res reg} {mv1 : moves}
    {args' : List (builtin_arg loc)} {res' : builtin_res mreg} {mv2 : moves} {s : RTL.node}
    (h : pair_instr_block ins b = some (.BSbuiltin ef args res mv1 args' res' mv2 s)) :
    ins = .Ibuiltin ef args res s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

theorem xtok_builtin {x : XInstruction} {ef : external_function}
    (h : ShapeMatching.xtok x = .builtin ef) : ∃ xargs xres, x = .builtin ef xargs xres := by
  cases x <;> simp_all [ShapeMatching.xtok]

/-- **Builtin blocks.** -/
theorem builtin_ok (P : Premises cfg context f env) (C : CallPremises.CallKeys cfg context f env)
    {ef : external_function} {args : List (builtin_arg reg)} {res : builtin_res reg}
    {mv1 : moves} {args' : List (builtin_arg loc)} {res' : builtin_res mreg} {mv2 : moves}
    {s : RTL.node} (hsh : A.code n = some (.BSbuiltin ef args res mv1 args' res' mv2 s)) :
    ShapeObligations.TransferOK cfg f env (.BSbuiltin ef args res mv1 args' res' mv2 s)
      (A.after n) (A.before n) := by
  obtain ⟨N⟩ := nodeBlock A hsh
  have hins : N.ins = .Ibuiltin ef args res s := pair_builtin N.pair
  obtain ⟨K, hT, hcore⟩ := callKeys C N (by rw [hins]; trivial)
  have ht := block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, ms', hms, hms', htok⟩ := ht
  obtain ⟨xa, xb, mid, cb, mv0, hsplit, hbtok, hmid, heb, hext, htr⟩ := prefix_moves P N hT hms
    (Q := .builtin ef :: (ms' ++ [.branch s])) (by simpa using htok)
  obtain ⟨core, xr, rfl, hcoret, hxr⟩ : ∃ core xr, xb = core :: xr ∧
      ShapeMatching.xtok core = .builtin ef ∧ xr.map ShapeMatching.xtok = ms' ++ [.branch s] := by
    rcases xb with _ | ⟨core, xr⟩
    · simp at hbtok
    · simp only [List.map_cons, List.cons.injEq] at hbtok
      exact ⟨core, xr, rfl, hbtok.1, hbtok.2⟩
  obtain ⟨xc, xbr, rfl, hxc, hbr⟩ := map_xtok_split hxr
  obtain ⟨y, rfl, hy⟩ := single_of_map hbr
  rw [xtok_branch hy] at hsplit heb
  obtain ⟨xargs, xres, rfl⟩ := xtok_builtin hcoret
  cases heb with
  | cons _ _ _ m2 _ ccore crest hecore herest =>
  obtain ⟨m3, cc, cbr, hcc, hcbr, hcrest⟩ := EntryBlockProof.emitsAll_append herest
  rw [emits_branch hcbr] at hcrest
  subst hcrest
  have hm2 : allocatedStackWords A.trace.coloring ≤ m2 :=
    Nat.le_trans hmid (EntryBlockProof.emitInstruction_slot _ _ _ _ hecore)
  have he := hecore
  simp only [emitInstruction, bind, Except.bind] at he
  split at he
  · cases he
  rename_i ys hys
  split at he
  · cases he
  rename_i rr hrr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  -- the key relation at the builtin
  have hc := core_at hsplit hcore
  rw [hins] at hc
  simp only [CallPremises.CallCore] at hc
  obtain ⟨hrk, hkd, hargs⟩ := hc
  obtain ⟨hl0, hl1⟩ := liveAt_split (t := A.trace) (i := N.idx) (pre := xa)
    (x := .builtin ef xargs xres) (rest := xc ++ [.branch s])
  rw [← hsplit] at hl0 hl1
  have hconf : ∀ v, xres = .BR v → ∀ y ∈ liveAt A.trace N.idx N.block.instructions (xa.length + 1),
      v ≠ y → Loc.diff (ColoringSound.locOf A.trace.coloring v) (ColoringSound.locOf A.trace.coloring y) := by
    intro v hv y hy hvy
    subst hv
    rw [hl1] at hy
    exact TraceConflicts.trace_conflicts A.trace_ok N.idx N.block N.block_get xa _ _ hsplit
      (v, setRemove [v] _) (by simp [InterferenceSound.requiredEdges, params_of_builtin_res]) y
      ((mem_setRemove _ _ _).2 ⟨hy, by simpa using Ne.symm hvy⟩) hvy
  have hkill : ∀ m ∈ destroyed_by_builtin ef, ∀ y ∈ liveAt A.trace N.idx N.block.instructions (xa.length + 1),
      y ∉ params_of_builtin_res xres → machineIndex m ≠ y →
        Loc.diff (.R m) (ColoringSound.locOf A.trace.coloring y) := by
    intro m hm y hy hyr hmy
    rw [hl1] at hy
    exact TraceConflicts.trace_killed A.trace_ok N.idx N.block N.block_get xa _ _ hsplit m
      (setRemove (params_of_builtin_res xres) _) (by
        simp only [InterferenceSound.requiredEdges, List.mem_append, List.mem_map]
        exact .inr ⟨m, hm, rfl⟩) y ((mem_setRemove _ _ _).2 ⟨hy, hyr⟩) hmy
  have hlive : ∀ z ∈ liveAt A.trace N.idx N.block.instructions (xa.length + 1),
      z ∉ params_of_builtin_res xres → z ∈ liveAt A.trace N.idx N.block.instructions xa.length := by
    intro z hz hzr
    rw [hl0]; rw [hl1] at hz
    have hm := (mem_setRemove _ _ _).2 ⟨hz, hzr⟩
    cases ef <;> simp only [liveBefore] <;> first
      | exact hm
      | exact (mem_addUses _ _ _).2 (.inl hm)
  obtain ⟨mvc, hexc, e1, he1, hb1⟩ := def_tail P N hT hsplit
    (allMv_of_map hxc hms') hm2 hcc
  obtain ⟨e2, he2, hg2, hb2⟩ := bres_step (env := env) hrk hkd hrr hconf hkill hlive hb1
  obtain ⟨e3, he3, hb3⟩ := bargs_any (env := env) hargs hys hb2
  obtain ⟨e4, he4, hle⟩ := htr e3 hb3
  -- the pairing
  have hpair := N.pair
  rw [hins] at hpair
  simp only [pair_instr_block, (hext []).1, List.append_nil, List.cons_append, List.nil_append,
    extract_moves, (hexc [] _).1, List.reverse_reverse] at hpair
  obtain ⟨_, hef⟩ := ShapeMatching.sumbool_refl (external_function_eq ef ef) rfl
  simp only [hef, extract_branch, check_succ_self] at hpair
  split at hpair
  case isFalse hne => exact absurd rfl hne
  simp only [Option.some.injEq] at hpair
  injection hpair with _ _ _ hmv1 hargs' hres' hmv2
  subst hmv1 hargs' hres' hmv2
  refine ⟨e4, ?_, hle⟩
  simp only [builtinResultGuard] at hg2
  simp only [transfer_aux, List.append_nil, List.reverse_reverse, he1, he2, hg2, ↓reduceIte]
  cases ef <;> simp only [builtinArgsStep] at he3 <;> simp only [he3] <;> exact he4

end Shapes

/-! ## The `BudgetObligation` fields

Each theorem below has the statement of the `BudgetObligation` field of the same name. -/

section Fields

variable {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function} {env : regenv}

/-- The premises, with `MoveStepFacts` discharged by `MoveStep.moveStepFacts`. -/
theorem Premises.of (side : MoveSideFacts cfg context f) (keys : ShapeKeys cfg context f env) :
    Premises cfg context f env := ⟨MoveStep.moveStepFacts cfg context f, side, keys⟩

variable (P : Premises cfg context f env)
include P

theorem nop_field : ∀ (A : BudgetObligations.Annotated cfg context f) n mv s, A.code n = some (.BSnop mv s) →
    MovesWithin env mv (A.after n) (A.before n) :=
  fun _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (nop_ok P h)

theorem op_field : ∀ (A : BudgetObligations.Annotated cfg context f) n op args res mv1 args' res' mv2 s,
    A.code n = some (.BSop op args res mv1 args' res' mv2 s) →
    ∃ M1 M2, MovesWithin env mv2 (A.after n) M1 ∧
      Within (transfer_use_def args res args' res' (X86.Machregs.destroyed_by_op op)) M1 M2 ∧
      MovesWithin env mv1 M2 (A.before n) :=
  fun _ _ _ _ _ _ _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (op_ok P h)

theorem opdead_field : ∀ (A : BudgetObligations.Annotated cfg context f) n op args res mv s,
    A.code n = some (.BSopdead op args res mv s) →
    GuardWithin (reg_unconstrained res) (A.after n) ∧ MovesWithin env mv (A.after n) (A.before n) :=
  fun _ _ _ _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (opdead_ok P h)

theorem load_field : ∀ (A : BudgetObligations.Annotated cfg context f) n chunk addr args dst mv1 args' dst' mv2 s,
    A.code n = some (.BSload chunk addr args dst mv1 args' dst' mv2 s) →
    ∃ M1 M2, MovesWithin env mv2 (A.after n) M1 ∧
      Within (transfer_use_def args dst args' dst' (X86.Machregs.destroyed_by_load chunk addr))
        M1 M2 ∧
      MovesWithin env mv1 M2 (A.before n) :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (load_ok P h)

theorem loaddead_field : ∀ (A : BudgetObligations.Annotated cfg context f) n chunk addr args dst mv s,
    A.code n = some (.BSloaddead chunk addr args dst mv s) →
    GuardWithin (reg_unconstrained dst) (A.after n) ∧ MovesWithin env mv (A.after n) (A.before n) :=
  fun _ _ _ _ _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (loaddead_ok P h)

theorem store_field : ∀ (A : BudgetObligations.Annotated cfg context f) n chunk addr args src mv args' src' s,
    A.code n = some (.BSstore chunk addr args src mv args' src' s) →
    GuardWithin (can_undef (X86.Machregs.destroyed_by_store chunk addr)) (A.after n) ∧
      ∃ M, Within (add_equations (src :: args) (src' :: args')) (A.after n) M ∧
        MovesWithin env mv M (A.before n) :=
  fun _ _ _ _ _ _ _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (store_ok P h)

theorem cond_field : ∀ (A : BudgetObligations.Annotated cfg context f) n cond args mv args' s1 s2,
    A.code n = some (.BScond cond args mv args' s1 s2) →
    GuardWithin (can_undef (X86.Machregs.destroyed_by_cond cond)) (A.after n) ∧
      ∃ M, Within (add_equations args args') (A.after n) M ∧ MovesWithin env mv M (A.before n) :=
  fun _ _ _ _ _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (cond_ok P h)

theorem jumptable_field : ∀ (A : BudgetObligations.Annotated cfg context f) n arg mv arg' tbl,
    A.code n = some (.BSjumptable arg mv arg' tbl) →
    GuardWithin (can_undef X86.Machregs.destroyed_by_jumptable) (A.after n) ∧
      ∃ M, MapWithin (add_equation { ekind := .Full, ereg := arg, eloc := .R arg' }) (A.after n) M ∧
        MovesWithin env mv M (A.before n) :=
  fun _ _ _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (jumptable_ok P h)

theorem return_none_field : ∀ (A : BudgetObligations.Annotated cfg context f) n mv,
    A.code n = some (.BSreturn none mv) → MovesWithin env mv empty_eqs (A.before n) :=
  fun _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (return_ok P h)

theorem return_some_field : ∀ (A : BudgetObligations.Annotated cfg context f) n arg mv,
    A.code n = some (.BSreturn (some arg) mv) →
    ∃ e1, add_equations_res arg (proj_sig_res f.fn_sig) (X86.Conventions1.loc_result f.fn_sig)
        empty_eqs = some e1 ∧ MovesWithin env mv e1 (A.before n) :=
  fun _ _ _ _ h => ShapeObligations.shapeObligation_of_transfer rfl (return_ok P h)

theorem tailcall_field (C : CallPremises.CallKeys cfg context f env)
    (hwt : RTLtyping.wt_function cfg f env)
    (hwin : X86_64.Archi.win64 cfg = false) :
    ∀ (A : BudgetObligations.Annotated cfg context f) n sg ros args mv1 ros',
    A.code n = some (.BStailcall sg ros args mv1 ros') →
    (Conventions.tailcall_is_possible cfg sg && decide (sg.sig_res = f.fn_sig.sig_res) &&
        ros_compatible_tailcall cfg ros') = true ∧
      ∃ e1 e2, add_equation_ros ros ros' empty_eqs = some e1 ∧
        add_equations_args args (proj_sig_args sg) (X86.Conventions1.loc_arguments cfg sg) e1 =
          some e2 ∧
        MovesWithin env mv1 e2 (A.before n) :=
  fun _ _ _ _ _ _ _ h => ShapeObligations.tailcallObligation_of_transfer (tailcall_ok P C hwt hwin h)

theorem call_field (C : CallPremises.CallKeys cfg context f env) :
    ∀ (A : BudgetObligations.Annotated cfg context f) n sg ros args res mv1 ros' mv2 s,
    A.code n = some (.BScall sg ros args res mv1 ros' mv2 s) →
    ∃ M1 M2 M3 M4, MovesWithin env mv2 (A.after n) M1 ∧
      Within (remove_equations_res res (X86.Conventions1.loc_result sg)) M1 M2 ∧
      GuardWithin (callResultGuard cfg res (X86.Conventions1.loc_result sg)) M2 ∧
      Within (add_equation_ros ros ros') M2 M3 ∧
      Within (add_equations_args args (proj_sig_args sg) (X86.Conventions1.loc_arguments cfg sg))
        M3 M4 ∧
      MovesWithin env mv1 M4 (A.before n) :=
  fun _ _ _ _ _ _ _ _ _ _ h => ShapeObligations.callObligation_of_transfer (call_ok P C h)

theorem builtin_field (C : CallPremises.CallKeys cfg context f env) :
    ∀ (A : BudgetObligations.Annotated cfg context f) n ef args res mv1 args' res' mv2 s,
    A.code n = some (.BSbuiltin ef args res mv1 args' res' mv2 s) →
    ∃ M1 M2 M3, MovesWithin env mv2 (A.after n) M1 ∧
      Within (remove_equations_builtin_res env res res') M1 M2 ∧
      GuardWithin (builtinResultGuard ef res res') M2 ∧
      Within (builtinArgsStep env ef args args') M2 M3 ∧
      MovesWithin env mv1 M3 (A.before n) :=
  fun _ _ _ _ _ _ _ _ _ _ h => ShapeObligations.builtinObligation_of_transfer (builtin_ok P C h)

end Fields

end CompCert4Lean.Allocator.Complete.ShapeProof
