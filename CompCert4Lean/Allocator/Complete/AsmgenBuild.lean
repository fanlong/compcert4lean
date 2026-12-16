import CompCert4Lean.Allocator.Complete.AsmgenXC
import CompCert4Lean.Allocator.Complete.BridgeAllocation

/-!
# `buildXTL` emits instructions whose variable classes Asmgen expects

`makeBlock_cx`: every instruction `makeBlock` builds for a well-typed, supported RTL
instruction satisfies `CX` (`AsmgenColours.XC`, relative to the build state's variables).
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.AsmgenBuild

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady CompCert4Lean.Allocator.Complete.AsmgenColours
open CompCert4Lean.Allocator.Complete.AsmgenXC
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix run_bind run_pure run_throw run_lift run_fixedPairs)
open CompCert4Lean.Allocator.Complete.XTLFixed (BInv)

/-- The variable of a machine register. -/
theorem machine_fx {s : BuildState} (hs : BInv s) (m : mreg) : Fx s.variables (machineIndex m) (.R m) := by
  obtain ⟨_, _, _, _, _, hm⟩ := hs
  exact (hm m).2

section
variable {cfg : CompCert4Lean.Config.CompilerConfig} (f : RTL.function) (types : RTLtyping.regenv)
  (R : RangeState) (info : RangeInfo)

/-- The range-root facts `makeBlock` relies on. -/
structure RootsOK : Prop where
  use : ∀ r, info.before.contains (regKey r) = true →
    Un R.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r)
  define : ∀ r, info.definitions.contains (regKey r) = true →
    Un R.variables (rangeRoot R.parents ((info.definitions[regKey r]?).getD 0)) (types r)

theorem mvin_un {V : Array Variable} {s d : Nat} {t t' : typ} (hs : Un V s t) (hd : Un V d t')
    (h : registerClass t = registerClass t') : MVin V s d := by
  unfold MVin MV
  exact ⟨hs.lt, hd.lt, ⟨hs.good, hd.good, by rw [hs.vclass, hd.vclass, h], hd.notInc⟩⟩

theorem mvin_un_fx {V : Array Variable} {s d : Nat} {t : typ} {l : loc} (hs : Un V s t) (hd : Fx V d l)
    (hl : l ≠ .R .FP0) (hni : ∀ o ty, l ≠ .S .Incoming o ty) (h : registerClass t = locationClass l) :
    MVin V s d := by
  unfold MVin MV
  exact ⟨hs.lt, hd.lt, ⟨hs.good, hd.good hl, by rw [hs.vclass, hd.vclass, h], hd.notInc hni⟩⟩

theorem mvin_fx_un {V : Array Variable} {s d : Nat} {t : typ} {l : loc} (hs : Fx V s l) (hd : Un V d t)
    (hl : l ≠ .R .FP0) (h : locationClass l = registerClass t) : MVin V s d := by
  unfold MVin MV
  exact ⟨hs.lt, hd.lt, ⟨hs.good hl, hd.good, by rw [hs.vclass, hd.vclass, h], hd.notInc⟩⟩

theorem resultLocation_run {sg : signature} {s s' : BuildState} {v : Nat}
    (h : (resultLocation sg).run s = .ok (v, s')) :
    s' = s ∧ ∃ r, v = machineIndex r ∧ r ≠ .FP0 ∧ machineClass r = registerClass (proj_sig_res sg) := by
  obtain ⟨r, hr, hn, hc⟩ := result_class sg
  unfold resultLocation at h
  rw [hr] at h
  obtain ⟨rfl, rfl⟩ := run_pure h
  exact ⟨rfl, r, rfl, hn, hc⟩

theorem mem_zip_idx {α β : Type} : ∀ {a : List α} {b : List β} {p : α × β}, p ∈ a.zip b →
    ∃ i : Nat, a[i]? = some p.1 ∧ b[i]? = some p.2
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: a, y :: b, p, h => by
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, rfl, rfl⟩
      · obtain ⟨i, h1, h2⟩ := mem_zip_idx h
        exact ⟨i + 1, h1, h2⟩

/-- Moving the arguments of a call into the argument locations. -/
theorem args_mvin (hw : X86_64.Archi.win64 cfg = false) {V : Array Variable} {sg : signature}
    (T : Registers.reg → typ) {args : List Registers.reg} {g : Registers.reg → Nat} {locs : List Nat}
    (hu : ∀ r ∈ args, Un V (g r) (T r))
    (hargs : args.map T = proj_sig_args sg)
    (hl : ∀ i < (X86.Conventions1.loc_arguments cfg sg).length, ∃ l v,
      (X86.Conventions1.loc_arguments cfg sg)[i]? = some (.One l) ∧ locs[i]? = some v ∧
        XTLFixed.fixedAt V v = some l) :
    ∀ p ∈ (args.map g).zip locs, MVin V p.1 p.2 := by
  intro p hp
  obtain ⟨i, h1, h2⟩ := mem_zip_idx hp
  rw [List.getElem?_map] at h1
  cases ha : args[i]? with
  | none => rw [ha] at h1; cases h1
  | some r =>
  rw [ha] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  have hi : i < args.length := (List.getElem?_eq_some_iff.mp ha).1
  have hil : i < (X86.Conventions1.loc_arguments cfg sg).length := by
    have := congrArg List.length hargs
    rw [List.length_map] at this
    rw [(loc_arguments_allOne cfg sg).2, ← this]; exact hi
  obtain ⟨l, v, hlv, hv, hfx⟩ := hl i hil
  rw [hv] at h2
  cases h2
  obtain ⟨l', ty, he, hty, hc, hn, hni⟩ := args_class cfg hw sg hlv
  cases he
  have htr : T r = ty := by
    have := congrArg (·[i]?) hargs
    simp only [List.getElem?_map, ha, Option.map_some] at this
    rw [hty] at this; exact Option.some.inj this
  rw [← h1]
  exact mvin_un_fx (hu r (List.mem_of_getElem? ha)) hfx hn hni (by rw [htr, hc])

/-- `e` is a variable of `V` that can stand for a value of type `t`. -/
def TA (V : Array Variable) (e : Nat) (t : typ) : Prop :=
  e < V.size ∧ NoFP0.Good (xv V) e ∧ vclass (xv V) e = registerClass t ∧ NotInc (xv V) e ∧
    NotSlot (xv V) e

theorem Un.ta {V : Array Variable} {e : Nat} {t t' : typ} (h : Un V e t)
    (hc : registerClass t = registerClass t') : TA V e t' :=
  ⟨h.lt, h.good, by rw [h.vclass, hc], h.notInc, h.notSlot⟩

theorem Fx.ta {V : Array Variable} {e : Nat} {m : mreg} {t : typ} (h : Fx V e (.R m)) (hm : m ≠ .FP0)
    (hc : machineClass m = registerClass t) : TA V e t :=
  ⟨h.lt, h.good (fun e => hm (by injection e)), by rw [h.vclass]; exact hc,
    h.notInc (fun _ _ e => nomatch e), h.notSlot⟩

theorem TA.mvin {V : Array Variable} {s d : Nat} {t : typ} (hs : TA V s t) (hd : TA V d t) :
    MVin V s d := by
  unfold MVin MV
  exact ⟨hs.1, hd.1, hs.2.1, hd.2.1, by rw [hs.2.2.1, hd.2.2.1], hd.2.2.2.1⟩

theorem map_eq_of_idx {α β γ : Type} {f : α → γ} {g : β → γ} {a : List α} {b : List β}
    (hl : a.length = b.length) (h : ∀ (i : Nat) x, a[i]? = some x → ∃ y, b[i]? = some y ∧ f x = g y) :
    a.map f = b.map g := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases ha : a[i]? with
  | none =>
      have : b[i]? = none := by
        rw [List.getElem?_eq_none_iff] at ha ⊢; omega
      rw [this]; rfl
  | some x =>
      obtain ⟨y, hy, he⟩ := h i x ha
      rw [hy]; simp [he]

theorem constrain_get : ∀ (vs : List Nat) (cs : List (Option mreg)) (i : Nat) (v : Nat), vs[i]? = some v →
    (constrainRegisters vs cs)[i]? = some (match cs[i]? with | some (some m) => machineIndex m | _ => v)
  | [], _, i, v, h => by simp at h
  | w :: vs, [], i, v, h => by
      simp only [constrainRegisters]
      simp only [List.getElem?_nil]; exact h
  | w :: vs, c :: cs, 0, v, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [constrainRegisters, List.getElem?_cons_zero]
      cases c <;> rfl
  | w :: vs, c :: cs, i + 1, v, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [constrainRegisters, List.getElem?_cons_succ]
      exact constrain_get vs cs i v h

/-- An operation and its moves, given typed actual operands. -/
theorem op_core {V : Array Variable} {op : operation} {aa : List Nat} {ar : Nat}
    (hs : opSupported op = true) (hm : op ≠ .Omove)
    (haa : aa.length = (type_of_operation op).1.length)
    (hta : ∀ (i : Nat) e, aa[i]? = some e → ∃ t, (type_of_operation op).1[i]? = some t ∧ TA V e t)
    (har : TA V ar (type_of_operation op).2)
    (hcons : BuiltinFacts.ConsX aa (operationConstraints op).1)
    (hres : ∀ m, (operationConstraints op).2 = some m → ar = machineIndex m) :
    AsmgenXC.CX cfg V (.op op aa ar) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, hs, hm, ?_, har.2.2.1, hcons, hres, fun ht => ?_, har.2.2.2.2⟩
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact har.1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨t, -, h⟩ := hta i _ (List.getElem?_eq_getElem hi)
      exact h.1
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact har.2.1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨t, -, h⟩ := hta i _ (List.getElem?_eq_getElem hi)
      exact h.2.1
  · exact map_eq_of_idx haa fun i e he => let ⟨t, ht, h⟩ := hta i e he; ⟨t, ht, h.2.2.1⟩
  · intro he; subst he
    exact two_args ht hs (List.length_eq_zero_iff.mp haa.symm)

theorem moves_ta {V : Array Variable} {src aa : List Nat} {tys : List typ}
    (hs : ∀ (i : Nat) v, src[i]? = some v → ∃ t, tys[i]? = some t ∧ TA V v t)
    (ha : ∀ (i : Nat) e, aa[i]? = some e → ∃ t, tys[i]? = some t ∧ TA V e t) :
    ∀ p ∈ src.zip aa, p.1 ≠ p.2 → MVin V p.1 p.2 := by
  intro p hp _
  obtain ⟨i, h1, h2⟩ := mem_zip_idx hp
  obtain ⟨t, ht, hst⟩ := hs i _ h1
  obtain ⟨t', ht', hdt⟩ := ha i _ h2
  rw [ht] at ht'; cases ht'
  exact hst.mvin hdt

theorem forall2_zip_mem {α β : Type} {P : α → β → Prop} :
    ∀ {a : List α} {b : List β}, BuiltinFacts.Forall2 P a b → ∀ p ∈ a.zip b, P p.1 p.2
  | _, _, .nil, p, hp => by simp at hp
  | _, _, .cons h t, p, hp => by
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h
      · exact forall2_zip_mem t p hp

theorem forall2_zip_mem' {α β : Type} {P : α → β → Prop} :
    ∀ {a : List α} {b : List β}, BuiltinFacts.Forall2 P a b → ∀ p ∈ b.zip a, P p.2 p.1
  | _, _, .nil, p, hp => by simp at hp
  | _, _, .cons h t, p, hp => by
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h
      · exact forall2_zip_mem' t p hp

theorem cx_branch {V : Array Variable} (n : RTL.node) : CX cfg V (.branch n) :=
  ⟨(fun _ h => nomatch h), trivial⟩

theorem mem_two {α : Type} {P : α → Prop} {l : List α} {a : α} (hl : ∀ x ∈ l, P x) (ha : P a) :
    ∀ x ∈ l ++ [a], P x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hl x hx
  · simp at hx; subst hx; exact ha

theorem map_un (T : Registers.reg → typ) {V : Array Variable} {g : Registers.reg → Nat} {rs : List Registers.reg}
    (h : ∀ r ∈ rs, Un V (g r) (T r)) :
    (rs.map g).map (vclass (xv V)) = (rs.map T).map registerClass := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons]
      rw [(h r List.mem_cons_self).vclass, ih fun r' hr => h r' (List.mem_cons_of_mem _ hr)]

theorem makeBlock_cx (hw : X86_64.Archi.win64 cfg = false) (i : RTL.instruction)
    (hwt : RTLtyping.wt_instr cfg f types i) (hsup : rtlInstrSupported i = true)
    (hroots : RootsOK types R info)
    (hbr : ∀ ef args res sc, i = .Ibuiltin ef args res sc →
      BridgeAllocation.RTLBuiltinReady f.fn_sig.sig_cc.cc_vararg.isSome types ef args res = true)
    {s s' : BuildState} {code : List XInstruction} (hs : BInv s) (hp : Prefix R.variables s.variables)
    (h : (makeBlock cfg f.fn_sig types R info i).run s = .ok (code, s')) :
    ∀ x ∈ code, CX cfg s'.variables x := by
  have hP : Prefix s.variables s'.variables := by
    have := XTLFixed.pres_unfold.mp (BuiltinFacts.pre_makeBlock s.variables cfg f.fn_sig types R info i) s
      ⟨⟨_, (hs.choose_spec.1)⟩, Extends.refl _⟩ code s' h
    exact ⟨this.2.1, this.2.2⟩
  have hs' : BInv s' := XTLFixed.pres_unfold.mp (XTLFixed.pres_makeBlock cfg f.fn_sig types R info i) s hs code s' h
  have hp' := hp.trans hP
  have hmx : ∀ m, Fx s'.variables (machineIndex m) (.R m) := machine_fx hs'
  unfold makeBlock at h
  simp only at h
  split at h
  rotate_left
  · obtain ⟨u, s1, h1, _⟩ := run_bind h; exact (run_throw h1).elim
  rename_i hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hcu, hcd⟩ := hchk
  have U0 : ∀ r ∈ RTL.instr_uses i,
      Un s.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
    fun r hr => (hroots.use r (hcu r hr)).mono hp
  have D0 : ∀ r ∈ (RTL.instr_defs i).toList,
      Un s.variables (rangeRoot R.parents ((info.definitions[regKey r]?).getD 0)) (types r) :=
    fun r hr => (hroots.define r (hcd r hr)).mono hp
  have U := fun r hr => (U0 r hr).mono hP
  have D := fun r hr => (D0 r hr).mono hP
  clear hcu hcd
  split at h
  case h_1 =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    simpa using cx_branch (cfg := cfg) _
  case h_2 a d sc =>
    obtain ⟨c1, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨hm, rfl⟩ := run_lift h1
    cases hwt with
    | wt_Iopmove _ _ _ hty _ =>
        refine mem_two (moveList_cx hm fun p hp _ => ?_) (cx_branch _)
        simp at hp; subst hp
        exact mvin_un (U a (by simp [RTL.instr_uses])) (D d (by simp [RTL.instr_defs])) (by rw [hty])
    | wt_Iop _ _ _ _ hop => exact absurd rfl hop
  case h_3 op args d sc hnm =>
    cases hwt with
    | wt_Iopmove r1 _ _ _ _ => exact (hnm r1 rfl rfl).elim
    | wt_Iop _ _ _ _ hop hargs hres _ =>
    have hsupp : opSupported op = true := by simpa [rtlInstrSupported] using hsup
    have ha0 : ∀ r ∈ args, Un s.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
      fun r hr => U0 r (by simpa [RTL.instr_uses] using hr)
    have hd0 := D0 d (by simp [RTL.instr_defs])
    have hty : ∀ (i : Nat) a, args[i]? = some a → (type_of_operation op).1[i]? = some (types a) := by
      intro i a ha
      rw [← hargs]
      show (List.map (fun r => types r) args)[i]? = _
      rw [List.getElem?_map, ha]; rfl
    have hsrc : ∀ V, Prefix s.variables V → ∀ (i : Nat) v,
        (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0))[i]? = some v →
        ∃ t, (type_of_operation op).1[i]? = some t ∧ TA V v t := by
      intro V hV i v hv
      rw [List.getElem?_map] at hv
      cases ha : args[i]? with
      | none => rw [ha] at hv; cases hv
      | some a =>
          rw [ha] at hv; cases hv
          exact ⟨_, hty i a ha, Un.ta (Un.mono (ha0 a (List.mem_of_getElem? ha)) hV) rfl⟩
    have hca : ∀ V, Prefix s.variables V → ∀ (i : Nat) e,
        (constrainRegisters (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0))
          (operationConstraints op).1)[i]? = some e →
        ∃ t, (type_of_operation op).1[i]? = some t ∧ TA V e t := by
      intro V hV i e he
      have hl := (constrainRegisters_spec
        (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (operationConstraints op).1).1
      have hi : i < args.length := by
        have := (List.getElem?_eq_some_iff.mp he).1; rw [hl, List.length_map] at this; exact this
      obtain ⟨a, ha⟩ : ∃ a, args[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
      have hv : (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0))[i]? =
          some (rangeRoot R.parents ((info.before[regKey a]?).getD 0)) := by
        rw [List.getElem?_map, ha]; rfl
      rw [constrain_get _ _ i _ hv] at he
      cases e' : (operationConstraints op).1[i]? with
      | some c =>
          cases c with
          | some m =>
              rw [e'] at he; cases he
              obtain ⟨hmn, ty, hty', hc⟩ := op_pin e'
              exact ⟨ty, hty', Fx.ta (Fx.mono (machine_fx hs m) hV) hmn hc⟩
          | none =>
              rw [e'] at he; cases he
              exact ⟨_, hty i a ha, Un.ta (Un.mono (ha0 a (List.mem_of_getElem? ha)) hV) rfl⟩
      | none =>
          rw [e'] at he; cases he
          exact ⟨_, hty i a ha, Un.ta (Un.mono (ha0 a (List.mem_of_getElem? ha)) hV) rfl⟩
    have hlen : (constrainRegisters (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0))
          (operationConstraints op).1).length = (type_of_operation op).1.length := by
      rw [(constrainRegisters_spec _ _).1, List.length_map, ← hargs]
      show _ = (List.map (fun r => types r) args).length
      rw [List.length_map]
    have hcons0 : ∀ (i : Nat) m, (operationConstraints op).1[i]? = some (some m) →
        ∀ e, (constrainRegisters (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0))
          (operationConstraints op).1)[i]? = some e → e = machineIndex m := by
      intro i m hc e he
      have hl := (constrainRegisters_spec
        (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (operationConstraints op).1).1
      have hi : i < (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)).length := by
        have := (List.getElem?_eq_some_iff.mp he).1; rw [hl] at this; exact this
      rw [constrain_get _ _ i _ (List.getElem?_eq_getElem hi), hc] at he
      exact (Option.some.inj he).symm
    split at h
    · rename_i hcond
      have htwo : twoAddress op = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.1
      obtain ⟨t, s1, h1, h⟩ := run_bind h
      obtain ⟨ut, p1⟩ := fresh_un _ h1
      rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      obtain ⟨ty0, tys, htys⟩ : ∃ ty0 tys, (type_of_operation op).1 = ty0 :: tys := by
        cases e : (type_of_operation op).1 with
        | nil => exact absurd e (two_args htwo hsupp)
        | cons a b => exact ⟨a, b, rfl⟩
      have hc0 := two_class htwo hsupp htys
      have hta : ∀ (i : Nat) e, (t :: (constrainRegisters (args.map fun r => rangeRoot R.parents
          ((info.before[regKey r]?).getD 0)) (operationConstraints op).1).tail)[i]? = some e →
          ∃ t', (type_of_operation op).1[i]? = some t' ∧ TA s'.variables e t' := by
        intro i e he
        cases i with
        | zero =>
            cases he
            refine ⟨ty0, by rw [htys]; rfl, Un.ta ut ?_⟩
            rw [hc0, hres]
        | succ i =>
            simp only [List.getElem?_cons_succ, List.getElem?_tail] at he
            exact hca _ p1 _ _ he
      have har : TA s'.variables t (type_of_operation op).2 := Un.ta ut (by rw [hres])
      have hlen' : (t :: (constrainRegisters (args.map fun r => rangeRoot R.parents
          ((info.before[regKey r]?).getD 0)) (operationConstraints op).1).tail).length =
          (type_of_operation op).1.length := by
        rw [List.length_cons, List.length_tail, hlen, htys]; simp
      have hcx := op_core (cfg := cfg) hsupp hop hlen' hta har (by
          intro i e m he hc
          cases i with
          | zero => exact absurd hc (two_pin0 htwo m)
          | succ i =>
              simp only [List.getElem?_cons_succ, List.getElem?_tail] at he
              exact hcons0 _ m hc e he)
        (fun m hm => by rw [two_noRes htwo] at hm; cases hm)
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | rfl) | hx) | rfl
      · exact moveList_cx hm1 (moves_ta (hsrc _ p1) hta) x hx
      · exact hcx
      · exact moveList_cx hm2 (fun p hp _ => by
          simp at hp; subst hp; exact har.mvin (Un.ta (Un.mono hd0 p1) (by rw [hres]))) x hx
      · exact cx_branch _
    · rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      have har : TA s'.variables ((Option.map machineIndex (operationConstraints op).2).getD
          (rangeRoot R.parents ((info.definitions[regKey d]?).getD 0))) (type_of_operation op).2 := by
        cases e : (operationConstraints op).2 with
        | none => exact Un.ta hd0 (by rw [hres])
        | some m =>
            obtain ⟨hmn, hc⟩ := op_resPin e
            exact Fx.ta (machine_fx hs m) hmn hc
      have hcx := op_core (cfg := cfg) hsupp hop hlen (hca _ (Prefix.refl _)) har
        (fun i e m he hc => hcons0 i m hc e he)
        (fun m hm => by rw [hm]; rfl)
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | rfl) | hx) | rfl
      · exact moveList_cx hm1 (moves_ta (hsrc _ (Prefix.refl _)) (hca _ (Prefix.refl _))) x hx
      · exact hcx
      · exact moveList_cx hm2 (fun p hp _ => by
          simp at hp; subst hp; exact har.mvin (Un.ta hd0 (by rw [hres]))) x hx
      · exact cx_branch _
  case h_4 ch ad args d sc =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Iload _ _ _ _ _ hargs hdst _ =>
        have ha := fun r hr => U r (by simpa [RTL.instr_uses] using hr)
        have hd := D d (by simp [RTL.instr_defs])
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro v hv
            simp only [instrVars, List.mem_cons, List.mem_map] at hv
            rcases hv with rfl | ⟨r, hr, rfl⟩
            · exact hd.lt
            · exact (ha r hr).lt
          · intro v hv
            simp only [List.mem_cons, List.mem_map] at hv
            rcases hv with rfl | ⟨r, hr, rfl⟩
            · exact hd.good
            · exact (ha r hr).good
          · rw [map_un _ ha, hargs]
          · rw [hd.vclass, hdst]
            exact ⟨load_class (by simpa [rtlInstrSupported] using hsup), hd.notInc⟩
        · exact cx_branch _
  case h_5 ch ad args src sc =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Istore _ _ _ _ _ hargs hsrc _ =>
        have ha := fun r hr => U r (by simp [RTL.instr_uses]; exact Or.inr hr)
        have hd := U src (by simp [RTL.instr_uses])
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro v hv
            simp only [instrVars, List.mem_cons, List.mem_map] at hv
            rcases hv with rfl | ⟨r, hr, rfl⟩
            · exact hd.lt
            · exact (ha r hr).lt
          · intro v hv
            simp only [List.mem_cons, List.mem_map] at hv
            rcases hv with rfl | ⟨r, hr, rfl⟩
            · exact hd.good
            · exact (ha r hr).good
          · rw [map_un _ ha, hargs]
          · rw [hd.vclass, hsrc]; exact store_class (by simpa [rtlInstrSupported] using hsup)
        · exact cx_branch _
  case h_6 sg ros args d sc =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨hlen, p1, hb1, hl⟩ := run_fixedPairs _ hs h1
    obtain ⟨res, s2, h2, h⟩ := run_bind h
    obtain ⟨hs2, r, rfl, hrn, hrc⟩ := resultLocation_run h2
    subst s2
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨c2, s4, h4, h⟩ := run_bind h
    obtain ⟨rfl, hs4⟩ := run_pure h
    subst s4
    cases hwt with
    | wt_Icall _ _ _ _ _ hros hargs hres _ =>
    have ha : ∀ r ∈ args, Un s1.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
      fun r hr => (U0 r (by cases ros <;> simp [RTL.instr_uses, hr])).mono p1
    obtain ⟨p3, hc1⟩ := parallel_cx (cfg := cfg) h3 (args_mvin hw types ha hargs hl)
    have hd := (D0 d (by simp [RTL.instr_defs])).mono (p1.trans p3)
    have hmv := mvin_fx_un ((machine_fx hs r).mono (p1.trans p3)) hd (fun e => hrn (by injection e))
      (by rw [hres, ← hrc]; rfl)
    obtain ⟨p4, hc2⟩ := parallel_cx (cfg := cfg) h4 (fun p hp => by simp at hp; subst hp; exact hmv)
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((hx | rfl) | hx) | rfl
    · exact (hc1 x hx).mono p4
    · refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · simp only [instrVars, List.mem_append, List.mem_singleton] at hv
        rcases hv with (hv | hv) | rfl
        · cases ros with
          | inl q =>
              simp only [targetUses, List.mem_singleton] at hv; subst hv
              exact (U q (by simp [RTL.instr_uses])).lt
          | inr _ => simp [targetUses] at hv
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          obtain ⟨l, w, -, hw', hfx⟩ := hl j (by rw [← hlen]; exact hj)
          rw [List.getElem?_eq_getElem hj] at hw'
          cases hw'
          exact Nat.lt_of_lt_of_le (XTLFixed.fixedAt_lt hfx) (p3.trans p4).1
        · exact (machine_fx hs' r).lt
      · cases ros with
        | inl q =>
            cases hv
            have hq := U q (by simp [RTL.instr_uses])
            exact ⟨hq.good, by rw [hq.vclass, hros]; rfl⟩
        | inr _ => cases hv
    · exact hc2 x hx
    · exact cx_branch _
  case h_7 sg ros args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨hlen, p1, hb1, hl⟩ := run_fixedPairs _ hs h1
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, hs3⟩ := run_pure h
    subst s3
    cases hwt with
    | wt_Itailcall _ _ _ hros hargs hres hposs =>
    have ha : ∀ r ∈ args, Un s1.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
      fun r hr => (U0 r (by cases ros <;> simp [RTL.instr_uses, hr])).mono p1
    obtain ⟨p3, hc1⟩ := parallel_cx (cfg := cfg) h3 (args_mvin hw types ha hargs hl)
    have hsz := tailcall_size hposs
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc1 x hx
    · refine ⟨fun v hv => ?_, fun v hv => ?_, fun g => ?_⟩
      · simp only [instrVars, List.mem_append] at hv
        rcases hv with hv | hv
        · cases ros with
          | inl q =>
              simp only [targetUses, List.mem_singleton] at hv; subst hv
              exact (U q (by simp [RTL.instr_uses])).lt
          | inr _ => simp [targetUses] at hv
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          obtain ⟨l, w, -, hw', hfx⟩ := hl j (by rw [← hlen]; exact hj)
          rw [List.getElem?_eq_getElem hj] at hw'
          cases hw'
          exact Nat.lt_of_lt_of_le (XTLFixed.fixedAt_lt hfx) p3.1
      · cases ros with
        | inl q =>
            cases hv
            have hq := U q (by simp [RTL.instr_uses])
            exact ⟨hq.good, by rw [hq.vclass, hros]; rfl⟩
        | inr _ => cases hv
      · simp only [CompCert4Lean.Backend.Lineartyping.wt_instr]
        rw [hsz]
        rfl
  case h_8 ef args res sc =>
    have hready := hbr ef args res sc rfl
    obtain ⟨hres2, hpin⟩ := BridgeAllocation.ready_pins hready
    have hsimple : BridgeAllocation.simpleRes res = true := by
      unfold BridgeAllocation.RTLBuiltinReady at hready
      simp only [Bool.and_eq_true] at hready; exact hready.1
    obtain ⟨c1, s3, h3, hA⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_lift h3
    obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
    obtain ⟨hm2, rfl⟩ := run_lift h4
    obtain ⟨rfl, hs'⟩ := run_pure hB
    subst hs'
    have hPA := (BuiltinFacts.constrainBuiltinArgs_pin (args.map (map_builtin_arg fun register =>
      rangeRoot R.parents (info.before[regKey register]?.getD 0))) (builtinConstraints ef).1).1.params
    have hPR := (BuiltinFacts.constrainBuiltinResult_pin (map_builtin_res (fun register =>
      rangeRoot R.parents (info.definitions[regKey register]?.getD 0)) res) (builtinConstraints ef).2).1.params
    rw [params_of_map_builtin_args] at hPA
    rw [params_of_map_builtin_res] at hPR
    have hus : ∀ r ∈ params_of_builtin_args args, Un s'.variables (rangeRoot R.parents (info.before[regKey r]?.getD 0)) (types r) :=
      fun r hr => U0 r (by simpa [RTL.instr_uses] using hr)
    have hds : ∀ r ∈ params_of_builtin_res res,
        Un s'.variables (rangeRoot R.parents (info.definitions[regKey r]?.getD 0)) (types r) := by
      intro r hr
      cases res with
      | BR x =>
          simp only [params_of_builtin_res, List.mem_singleton] at hr; subst r
          exact D0 x (by simp [RTL.instr_defs])
      | BR_none => simp [params_of_builtin_res] at hr
      | BR_splitlong _ _ => simp [BridgeAllocation.simpleRes] at hsimple
    -- leaves of the constrained arguments
    have hleaf : ∀ y ∈ params_of_builtin_args (constrainBuiltinArgs (args.map (map_builtin_arg fun register =>
        rangeRoot R.parents (info.before[regKey register]?.getD 0))) (builtinConstraints ef).1).1,
        (∃ r ∈ params_of_builtin_args args, Un s'.variables y (types r)) ∨
          ∃ m, some m ∈ (builtinConstraints ef).1 ∧ Fx s'.variables y (.R m) ∧ m ≠ .FP0 := by
      intro y hy
      obtain ⟨x, hx, hp⟩ := hPA.mem y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      rcases hp with rfl | ⟨m, hm, rfl⟩
      · exact .inl ⟨r, hr, hus r hr⟩
      · refine .inr ⟨m, hm, machine_fx hs m, fun e => ?_⟩
        have := BridgeAllocation.pins_int ef m hm
        subst e; cases this
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((hx | rfl) | hx) | rfl
    · rw [params_of_map_builtin_args] at hm1
      refine moveList_cx hm1 (fun p hp hne => ?_) x hx
      have hp' := forall2_zip_mem hPA p hp
      obtain ⟨r, hr, e⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rcases hp' with h' | ⟨m, hm, h'⟩
      · exact absurd h'.symm hne
      · rw [h', ← e]
        have hm0 := BridgeAllocation.pins_int ef m hm
        refine mvin_un_fx (hus r hr) (machine_fx hs m) (fun e' => ?_) (fun _ _ e' => nomatch e') ?_
        · injection e' with e'; subst e'; cases hm0
        · rw [hpin (by intro he; rw [he] at hm; cases hm) r hr]; exact hm0.symm
    · refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
      · simp only [instrVars, List.mem_append] at hv
        rcases hv with hv | hv
        · rcases hleaf v hv with ⟨r, -, hu⟩ | ⟨m, -, hf, -⟩
          · exact hu.lt
          · exact hf.lt
        · obtain ⟨x, hx, hp⟩ := hPR.mem v hv
          rw [hres2] at hp
          rcases hp with rfl | ⟨m, hm, _⟩
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            exact (hds r hr).lt
          · cases hm
      · rcases hleaf v hv with ⟨r, -, hu⟩ | ⟨m, -, hf, hmn⟩
        · exact ⟨hu.good, hu.notSlot⟩
        · exact ⟨hf.good (fun e => hmn (by injection e)), hf.notSlot⟩
      · obtain ⟨x, hx, hp⟩ := hPR.mem v hv
        rw [hres2] at hp
        rcases hp with rfl | ⟨m, hm, _⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact ⟨(hds r hr).good, (hds r hr).notInc⟩
        · cases hm
    · rw [params_of_map_builtin_res] at hm2
      refine moveList_cx hm2 (fun p hp hne => ?_) x hx
      have hp' := forall2_zip_mem' hPR p hp
      rw [hres2] at hp'
      rcases hp' with h' | ⟨m, hm, _⟩
      · exact absurd h' hne
      · cases hm
    · exact cx_branch _
  case h_9 c args s1 s2 =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Icond _ _ _ _ hargs _ _ =>
        have ha := fun r hr => U r (by simpa [RTL.instr_uses] using hr)
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          simp only [instrVars, List.mem_map] at hv
          obtain ⟨r, hr, rfl⟩ := hv
          exact (ha r hr).lt
        · intro v hv
          simp only [List.mem_map] at hv
          obtain ⟨r, hr, rfl⟩ := hv
          exact (ha r hr).good
        · rw [map_un _ ha, hargs]
  case h_10 a tbl =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Ijumptable _ _ harg _ _ =>
        have ha := U a (by simp [RTL.instr_uses])
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact ⟨by simp [instrVars, ha.lt], ha.good, by rw [ha.vclass, harg]; rfl⟩
  case h_11 =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨(fun _ h => nomatch h), trivial⟩
  case h_12 a =>
    obtain ⟨res, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, r, rfl, hrn, hrc⟩ := resultLocation_run h1
    obtain ⟨c, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Ireturn_some _ _ _ harg _ =>
        have ha := U0 a (by simp [RTL.instr_uses])
        have hmv := mvin_un_fx ha (machine_fx hs r) (fun e => hrn (by injection e))
          (fun _ _ e => nomatch e) (by rw [harg, ← hrc]; rfl)
        obtain ⟨-, hc⟩ := parallel_cx (cfg := cfg) h2 (fun p hp => by simp at hp; subst hp; exact hmv)
        refine mem_two hc ⟨?_, trivial⟩
        simp only [instrVars, List.mem_singleton]
        rintro v rfl
        exact (machine_fx hs' r).lt

end

end CompCert4Lean.Allocator.Complete.AsmgenBuild
