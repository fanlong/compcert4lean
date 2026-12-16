import CompCert4Lean.Allocator.Complete.KeyTypesMoves
import CompCert4Lean.Allocator.Complete.AsmgenBuildXTL
import CompCert4Lean.Allocator.Complete.ElimOperandsProof
import CompCert4Lean.Allocator.Complete.KeyTypesFacts
import CompCert4Lean.Allocator.Complete.ShapeWebsProof
import CompCert4Lean.Allocator.Complete.EntryLiveRoots

/-!
# Every move of the initial XTL is typed

`movesTyped` proves `KeyTypesMoves.MovesTyped`. The builders are tracked against their own
variable table (`MB`, `MI`): a move copies between variables of one type, goes into a
machine-register variable, goes from one into a range root, or moves between a slot-fixed
variable and a variable of the slot's type. These survive extending the table, and the final
function keeps the initial table's entries (`Ext`), where machine-register variables have type
`Tany64` and slot-fixed variables their slot's type.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.KeyTypesMovesProof

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady
open CompCert4Lean.Allocator.Complete.AsmgenXC CompCert4Lean.Allocator.Complete.AsmgenBuild
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix run_bind run_pure run_throw run_lift run_fixedPairs)
open CompCert4Lean.Allocator.Complete.XTLFixed (BInv fixedAt)

/-! ## Typed moves relative to a variable table -/

/-- `v` is a variable of `V` of type `ty`. -/
def TyV (V : Array Variable) (v : Nat) (ty : typ) : Prop := ∃ x, V[v]? = some x ∧ x.type = ty

/-- `v` is fixed to a machine register. -/
def MR (V : Array Variable) (v : Nat) : Prop := ∃ m, fixedAt V v = some (.R m)

/-- A typed move from `s` to `d`, relative to `V`, with range roots `Root`. -/
def MB (V : Array Variable) (Root : Nat → Prop) (s d : Nat) : Prop :=
  (∃ ty, TyV V s ty ∧ TyV V d ty) ∨ MR V d ∨ (MR V s ∧ Root d) ∨
    (∃ sl o ty, TyV V s ty ∧ fixedAt V d = some (.S sl o ty)) ∨
    (∃ sl o ty, fixedAt V s = some (.S sl o ty) ∧ TyV V d ty)

/-- Every move of an instruction is typed. -/
def MI (V : Array Variable) (Root : Nat → Prop) : XInstruction → Prop
  | .move s d => MB V Root s d
  | .parmove ss ds _ _ => ∀ p ∈ ss.zip ds, MB V Root p.1 p.2
  | _ => True

section
variable {V V' : Array Variable} {Root : Nat → Prop}

theorem TyV.mono {v : Nat} {ty : typ} (h : TyV V v ty) (hV : Prefix V V') : TyV V' v ty := by
  obtain ⟨x, hx, ht⟩ := h
  exact ⟨x, by rw [hV.2 v (Array.getElem?_eq_some_iff.mp hx).1]; exact hx, ht⟩

theorem MR.mono {v : Nat} (h : MR V v) (hV : Prefix V V') : MR V' v :=
  let ⟨m, hm⟩ := h; ⟨m, hV.fixedAt hm⟩

theorem MB.mono {s d : Nat} (h : MB V Root s d) (hV : Prefix V V') : MB V' Root s d := by
  rcases h with ⟨ty, h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨sl, o, ty, h1, h2⟩ | ⟨sl, o, ty, h1, h2⟩
  · exact .inl ⟨ty, h1.mono hV, h2.mono hV⟩
  · exact .inr (.inl (h.mono hV))
  · exact .inr (.inr (.inl ⟨h1.mono hV, h2⟩))
  · exact .inr (.inr (.inr (.inl ⟨sl, o, ty, h1.mono hV, hV.fixedAt h2⟩)))
  · exact .inr (.inr (.inr (.inr ⟨sl, o, ty, hV.fixedAt h1, h2.mono hV⟩)))

theorem MI.mono {x : XInstruction} (h : MI V Root x) (hV : Prefix V V') : MI V' Root x := by
  cases x <;> simp only [MI] at h ⊢
  · exact h.mono hV
  · exact fun p hp => (h p hp).mono hV
  all_goals trivial

theorem tyV_un {v : Nat} {t : typ} (h : Un V v t) : TyV V v t := ⟨_, h, rfl⟩

theorem mr_fx {v : Nat} {m : mreg} (h : Fx V v (.R m)) : MR V v := ⟨m, h⟩

theorem MB.same {s d : Nat} {t : typ} (hs : TyV V s t) (hd : TyV V d t) : MB V Root s d :=
  .inl ⟨t, hs, hd⟩

theorem MB.toMR {s d : Nat} (hd : MR V d) : MB V Root s d := .inr (.inl hd)

theorem MB.fromMR {s d : Nat} (hs : MR V s) (hd : Root d ∨ MR V d) : MB V Root s d := by
  rcases hd with hd | hd
  · exact .inr (.inr (.inl ⟨hs, hd⟩))
  · exact .inr (.inl hd)

end

/-! ## Move builders -/

theorem moveList_mi {V : Array Variable} {Root : Nat → Prop} {a b : List Nat}
    {code : List XInstruction}
    (h : moveList a b = .ok code) (hm : ∀ p ∈ a.zip b, p.1 ≠ p.2 → MB V Root p.1 p.2) :
    ∀ x ∈ code, MI V Root x := by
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
      exact hm _ hp e
  · simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem parallel_mi {Root : Nat → Prop} {a b : List Nat} {s s' : BuildState}
    {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s'))
    (hm : ∀ p ∈ a.zip b, MB s.variables Root p.1 p.2) :
    Prefix s.variables s'.variables ∧ ∀ x ∈ code, MI s'.variables Root x := by
  unfold parallel at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨Prefix.refl _, fun _ h => nomatch h⟩
    · obtain ⟨hm', rfl⟩ := run_lift h
      exact ⟨Prefix.refl _, moveList_mi hm' fun p hp _ => hm p hp⟩
    · obtain ⟨it, s2, h2, h⟩ := run_bind h
      obtain ⟨ft, s3, h3, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨-, p2⟩ := fresh_un _ h2
      obtain ⟨-, p3⟩ := fresh_un _ h3
      have p := p2.trans p3
      refine ⟨p, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      exact fun q hq => (hm q hq).mono p
  · obtain ⟨u, s1, h1, _⟩ := run_bind h
    exact (run_throw h1).elim

/-! ## Calling conventions -/

/-- An argument location is a register or an outgoing slot of the argument's type. -/
def ArgLoc (l : loc) (ty : typ) : Prop := (∃ m, l = .R m) ∨ ∃ o, l = .S .Outgoing o ty

open CompCert4Lean.X86.Conventions1 in
theorem elf64_ty : ∀ (tys : List typ) (ir fr ofs : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z)
    (i : Nat) (p : rpair loc), (loc_arguments_elf64 tys ir fr ofs)[i]? = some p →
      ∃ l ty, p = .One l ∧ tys[i]? = some ty ∧ ArgLoc l ty
  | [], _, _, _, i, p, h => by simp [loc_arguments_elf64] at h
  | ty :: tys, ir, fr, ofs, i, p, h => by
      simp only [loc_arguments_elf64] at h
      split at h <;> split at h <;>
        (rcases i with _ | i
         · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
           subst h
           first
             | exact ⟨_, _, rfl, rfl, .inr ⟨_, rfl⟩⟩
             | exact ⟨_, _, rfl, rfl, .inl ⟨_, rfl⟩⟩
         · simp only [List.getElem?_cons_succ] at h
           obtain ⟨l, t, h1, h2, h3⟩ := elf64_ty tys _ _ _ i p h
           exact ⟨l, t, h1, by simpa using h2, h3⟩)

open CompCert4Lean.X86.Conventions1 in
theorem win64_ty : ∀ (tys : List typ) (r ofs : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z)
    (i : Nat) (p : rpair loc), (loc_arguments_win64 tys r ofs)[i]? = some p →
      ∃ l ty, p = .One l ∧ tys[i]? = some ty ∧ ArgLoc l ty
  | [], _, _, i, p, h => by simp [loc_arguments_win64] at h
  | ty :: tys, r, ofs, i, p, h => by
      simp only [loc_arguments_win64] at h
      split at h <;> split at h <;>
        (rcases i with _ | i
         · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
           subst h
           first
             | exact ⟨_, _, rfl, rfl, .inr ⟨_, rfl⟩⟩
             | exact ⟨_, _, rfl, rfl, .inl ⟨_, rfl⟩⟩
         · simp only [List.getElem?_cons_succ] at h
           obtain ⟨l, t, h1, h2, h3⟩ := win64_ty tys _ _ i p h
           exact ⟨l, t, h1, by simpa using h2, h3⟩)

theorem args_ty (cfg : CompCert4Lean.Config.CompilerConfig) (sg : signature) {i : Nat}
    {p : rpair loc} (h : (X86.Conventions1.loc_arguments cfg sg)[i]? = some p) :
    ∃ l ty, p = .One l ∧ (proj_sig_args sg)[i]? = some ty ∧ ArgLoc l ty := by
  unfold X86.Conventions1.loc_arguments at h
  simp only [show X86_64.Archi.ptr64 = true from rfl, ite_true] at h
  split at h
  · exact win64_ty _ _ _ i p h
  · exact elf64_ty _ _ _ _ i p h

theorem params_ty (cfg : CompCert4Lean.Config.CompilerConfig) (sg : signature) {i : Nat}
    {p : rpair loc} (h : (Conventions.loc_parameters cfg sg)[i]? = some p) :
    ∃ l ty, p = .One l ∧ (proj_sig_args sg)[i]? = some ty ∧
      ((∃ m, l = .R m) ∨ ∃ o, l = .S .Incoming o ty) := by
  unfold Conventions.loc_parameters at h
  rw [List.getElem?_map] at h
  cases hq : (X86.Conventions1.loc_arguments cfg sg)[i]? with
  | none => rw [hq] at h; cases h
  | some q =>
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨l, ty, rfl, h1, h2⟩ := args_ty cfg sg hq
      refine ⟨_, ty, rfl, h1, ?_⟩
      rcases h2 with ⟨m, rfl⟩ | ⟨o, rfl⟩
      · exact .inl ⟨m, rfl⟩
      · exact .inr ⟨o, rfl⟩

/-! ## Blocks -/

theorem TyV.uniq {V : Array Variable} {v : Nat} {t t' : typ} (h : TyV V v t) (h' : TyV V v t') :
    t = t' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  rw [hx] at hy; cases hy; rfl

theorem not_mr_un {V : Array Variable} {v : Nat} {t : typ} (h : Un V v t) : ¬ MR V v := by
  rintro ⟨m, hm⟩
  unfold fixedAt at hm
  rw [h] at hm
  cases hm

theorem two_head {op : operation} (h : twoAddress op = true) : ∀ t ts, (type_of_operation op).1 = t :: ts →
    (type_of_operation op).2 ∈ ts → t = (type_of_operation op).2 := by
  cases op <;> simp_all [twoAddress, type_of_operation]

/-- A constrained operand is the source operand or a machine-register variable. -/
theorem constrain_src {V : Array Variable} (hmx : ∀ m, MR V (machineIndex m)) {src : List Nat}
    {cs : List (Option mreg)} {i : Nat} {e : Nat} (he : (constrainRegisters src cs)[i]? = some e) :
    src[i]? = some e ∨ MR V e := by
  have hl := (constrainRegisters_spec src cs).1
  have hi : i < src.length := by
    have := (List.getElem?_eq_some_iff.mp he).1; rw [hl] at this; exact this
  rw [constrain_get _ _ i _ (List.getElem?_eq_getElem hi)] at he
  split at he
  · cases he; exact .inr (hmx _)
  · cases he; exact .inl (List.getElem?_eq_getElem hi)

/-- Moving the arguments of a call into the argument locations. -/
theorem args_mb {cfg : CompCert4Lean.Config.CompilerConfig} {V : Array Variable} {Root : Nat → Prop}
    {sg : signature} (T : Registers.reg → typ) {args : List Registers.reg} {g : Registers.reg → Nat}
    {locs : List Nat} (hu : ∀ r ∈ args, TyV V (g r) (T r))
    (hargs : args.map T = proj_sig_args sg)
    (hl : ∀ i < (X86.Conventions1.loc_arguments cfg sg).length, ∃ l v,
      (X86.Conventions1.loc_arguments cfg sg)[i]? = some (.One l) ∧ locs[i]? = some v ∧
        fixedAt V v = some l) :
    ∀ p ∈ (args.map g).zip locs, MB V Root p.1 p.2 := by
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
  obtain ⟨l', ty, he, hty, hal⟩ := args_ty cfg sg hlv
  cases he
  have htr : T r = ty := by
    have := congrArg (·[i]?) hargs
    simp only [List.getElem?_map, ha, Option.map_some] at this
    rw [hty] at this; exact Option.some.inj this
  rw [← h1]
  rcases hal with ⟨m, rfl⟩ | ⟨o, rfl⟩
  · exact MB.toMR ⟨m, hfx⟩
  · exact .inr (.inr (.inr (.inl ⟨_, _, _, htr ▸ hu r (List.mem_of_getElem? ha), hfx⟩)))

theorem nomove {V : Array Variable} {Root : Nat → Prop} {code : List XInstruction}
    (h : ∀ x ∈ code, ∀ s d, x ≠ .move s d) (h' : ∀ x ∈ code, ∀ ss ds a b, x ≠ .parmove ss ds a b) :
    ∀ x ∈ code, MI V Root x := by
  intro x hx
  cases x <;> simp only [MI] <;> first | trivial | exact (h _ hx _ _ rfl).elim |
    exact (h' _ hx _ _ _ _ rfl).elim

theorem makeBlock_mi {cfg : CompCert4Lean.Config.CompilerConfig} {f : RTL.function}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo} {Root : Nat → Prop}
    (i : RTL.instruction) (hwt : RTLtyping.wt_instr cfg f types i)
    (hroots : RootsOK types R info)
    (hdefR : ∀ k : Nat, Root (rangeRoot R.parents ((info.definitions[k]?).getD 0)) ∨
      rangeRoot R.parents ((info.definitions[k]?).getD 0) = machineIndex .AX)
    {s s' : BuildState} {code : List XInstruction} (hs : BInv s) (hp : Prefix R.variables s.variables)
    (h : (makeBlock cfg f.fn_sig types R info i).run s = .ok (code, s')) :
    ∀ x ∈ code, MI s'.variables Root x := by
  have hmx : ∀ V, Prefix s.variables V → ∀ m, MR V (machineIndex m) :=
    fun V hV m => mr_fx ((machine_fx hs m).mono hV)
  have DR : ∀ V, Prefix s.variables V → ∀ k : Nat, Root (rangeRoot R.parents ((info.definitions[k]?).getD 0)) ∨
      MR V (rangeRoot R.parents ((info.definitions[k]?).getD 0)) := by
    intro V hV k
    rcases hdefR k with h | h
    · exact .inl h
    · rw [h]; exact .inr (hmx V hV _)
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
  clear hcu hcd
  split at h
  case h_2 a d sc =>
    obtain ⟨c1, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨hm, rfl⟩ := run_lift h1
    cases hwt with
    | wt_Iopmove _ _ _ hty _ =>
        refine mem_two (moveList_mi hm fun p hp _ => ?_) trivial
        simp at hp; subst hp
        exact MB.same (tyV_un (U0 a (by simp [RTL.instr_uses])))
          (by rw [← hty]; exact tyV_un (D0 d (by simp [RTL.instr_defs])))
    | wt_Iop _ _ _ _ hop => exact absurd rfl hop
  case h_3 op args d sc hnm =>
    cases hwt with
    | wt_Iopmove r1 _ _ _ _ => exact (hnm r1 rfl rfl).elim
    | wt_Iop _ _ _ _ hop hargs hres _ =>
    have ha0 : ∀ r ∈ args, Un s.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
      fun r hr => U0 r (by simpa [RTL.instr_uses] using hr)
    have hd0 := D0 d (by simp [RTL.instr_defs])
    have hsrc : ∀ (i : Nat) v,
        (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0))[i]? = some v →
        ∃ a, args[i]? = some a ∧ Un s.variables v (types a) := by
      intro i v hv
      rw [List.getElem?_map] at hv
      cases ha : args[i]? with
      | none => rw [ha] at hv; cases hv
      | some a => rw [ha] at hv; cases hv; exact ⟨a, rfl, ha0 a (List.mem_of_getElem? ha)⟩
    generalize (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)) = src at h hsrc
    have hdr := DR s.variables (Prefix.refl _) (regKey d)
    generalize rangeRoot R.parents ((info.definitions[regKey d]?).getD 0) = dv at h hd0 hdr
    have hca : ∀ (i : Nat) e, (constrainRegisters src (operationConstraints op).1)[i]? = some e →
        src[i]? = some e ∨ MR s.variables e :=
      fun i e he => constrain_src (hmx _ (Prefix.refl _)) he
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨htwo, -⟩, hcont⟩ := hcond
      rw [two_noRes htwo] at hcont
      simp only [Option.map_none, Option.getD_none] at hcont
      obtain ⟨t, s1, h1, h⟩ := run_bind h
      obtain ⟨ut, p1⟩ := fresh_un _ h1
      rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      have hty0 : ∀ a, args[0]? = some a → types a = types d := by
        intro a ha
        obtain ⟨j, hj⟩ : ∃ j : Nat, (constrainRegisters src (operationConstraints op).1).tail[j]? = some dv := by
          have := List.elem_iff.mp hcont
          obtain ⟨j, hj, e⟩ := List.getElem_of_mem this
          exact ⟨j, by rw [List.getElem?_eq_getElem hj, e]⟩
        rw [List.getElem?_tail] at hj
        rcases hca _ _ hj with hj | hj
        · obtain ⟨b, hb, hub⟩ := hsrc _ _ hj
          have hbd : types b = types d := TyV.uniq (tyV_un hub) (tyV_un hd0)
          cases args with
          | nil => simp at ha
          | cons a0 rest =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
              subst ha
              simp only [List.getElem?_cons_succ] at hb
              have hm : (type_of_operation op).2 ∈ rest.map types := by
                rw [← hres, ← hbd]; exact List.mem_map_of_mem (List.mem_of_getElem? hb)
              exact (two_head htwo (types a0) (rest.map types) hargs.symm hm).trans hres.symm
        · exact absurd hj (not_mr_un hd0)
      have hsrc' : ∀ (i : Nat) v, src[i]? = some v → ∃ a, args[i]? = some a ∧ TyV s'.variables v (types a) :=
        fun i v hv => let ⟨a, ha, hu⟩ := hsrc i v hv; ⟨a, ha, tyV_un (hu.mono p1)⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | rfl) | hx) | rfl
      · refine moveList_mi hm1 (fun p hp hne => ?_) x hx
        obtain ⟨i, h1, h2⟩ := mem_zip_idx hp
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
            obtain ⟨a, ha, hu⟩ := hsrc' 0 _ h1
            rw [← h2]
            exact MB.same (t := types d) (by rw [← hty0 a ha]; exact hu) (tyV_un ut)
        | succ i =>
            simp only [List.getElem?_cons_succ, List.getElem?_tail] at h2
            rcases hca _ _ h2 with h2 | h2
            · rw [h1] at h2; exact absurd (Option.some.inj h2) hne
            · exact MB.toMR (h2.mono p1)
      · trivial
      · refine moveList_mi hm2 (fun p hp _ => ?_) x hx
        simp at hp; subst hp
        exact MB.same (tyV_un ut) (tyV_un (hd0.mono p1))
      · trivial
    · rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | rfl) | hx) | rfl
      · refine moveList_mi hm1 (fun p hp hne => ?_) x hx
        obtain ⟨i, h1, h2⟩ := mem_zip_idx hp
        rcases hca _ _ h2 with h2 | h2
        · rw [h1] at h2; exact absurd (Option.some.inj h2) hne
        · exact MB.toMR h2
      · trivial
      · refine moveList_mi hm2 (fun p hp hne => ?_) x hx
        simp at hp; subst hp
        cases e : (operationConstraints op).2 with
        | none => simp [e] at hne
        | some m =>
            simp only [e, Option.map_some, Option.getD_some]
            exact MB.fromMR (hmx _ (Prefix.refl _) m) hdr
      · trivial
  case h_6 sg ros args d sc =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨hlen, p1, hb1, hl⟩ := run_fixedPairs _ hs h1
    obtain ⟨res, s2, h2, h⟩ := run_bind h
    obtain ⟨hs2, r, rfl, -, -⟩ := resultLocation_run h2
    subst s2
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨c2, s4, h4, h⟩ := run_bind h
    obtain ⟨rfl, hs4⟩ := run_pure h
    subst s4
    cases hwt with
    | wt_Icall _ _ _ _ _ hros hargs hres _ =>
    have ha : ∀ r ∈ args, TyV s1.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
      fun r hr => tyV_un ((U0 r (by cases ros <;> simp [RTL.instr_uses, hr])).mono p1)
    obtain ⟨p3, hc1⟩ := parallel_mi (Root := Root) h3 (args_mb types ha hargs hl)
    obtain ⟨p4, hc2⟩ := parallel_mi (Root := Root) h4 (fun p hp => by
      simp at hp; subst hp
      exact MB.fromMR (hmx _ (p1.trans p3) r) (DR _ (p1.trans p3) _))
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((hx | rfl) | hx) | rfl
    · exact (hc1 x hx).mono p4
    · trivial
    · exact hc2 x hx
    · trivial
  case h_7 sg ros args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨hlen, p1, hb1, hl⟩ := run_fixedPairs _ hs h1
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, hs3⟩ := run_pure h
    subst s3
    cases hwt with
    | wt_Itailcall _ _ _ hros hargs hres hposs =>
    have ha : ∀ r ∈ args, TyV s1.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
      fun r hr => tyV_un ((U0 r (by cases ros <;> simp [RTL.instr_uses, hr])).mono p1)
    obtain ⟨p3, hc1⟩ := parallel_mi (Root := Root) h3 (args_mb types ha hargs hl)
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc1 x hx
    · trivial
  case h_8 ef args res sc =>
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
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((hx | rfl) | hx) | rfl
    · rw [params_of_map_builtin_args] at hm1
      refine moveList_mi hm1 (fun p hp hne => ?_) x hx
      rcases forall2_zip_mem hPA p hp with h' | ⟨m, -, h'⟩
      · exact absurd h'.symm hne
      · rw [h']; exact MB.toMR (hmx _ (Prefix.refl _) m)
    · trivial
    · rw [params_of_map_builtin_res] at hm2
      refine moveList_mi hm2 (fun p hp hne => ?_) x hx
      have hp' := forall2_zip_mem' hPR p hp
      obtain ⟨r, -, e⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      rcases hp' with h' | ⟨m, -, h'⟩
      · exact absurd h' hne
      · rw [h', ← e]; exact MB.fromMR (hmx _ (Prefix.refl _) m) (DR _ (Prefix.refl _) _)
    · trivial
  case h_12 a =>
    obtain ⟨res, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, r, rfl, -, -⟩ := resultLocation_run h1
    obtain ⟨c, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, hc⟩ := parallel_mi (Root := Root) h2 (fun p hp => by
      simp at hp; subst hp; exact MB.toMR (hmx _ (Prefix.refl _) r))
    exact mem_two hc trivial
  all_goals
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact nomove (by simp) (by simp)

/-! ## The build -/

/-- The range roots of a split: roots of an index of the parameter map or of an entry map. -/
def RootOf (R : RangeState) (P : IndexMap) (d : Nat) : Prop :=
  ∃ m ∈ P :: R.entries.toList.flatMap (fun e : RangeInfo => [e.before, e.after, e.uses, e.definitions]),
    ∃ (k i : Nat), m[k]? = some i ∧ rangeRoot R.parents i = d

theorem rootOf_defs {R : RangeState} {P : IndexMap} (h0 : rangeRoot R.parents 0 = 0) (idx k : Nat) :
    RootOf R P (rangeRoot R.parents (((R.entries[idx]?.getD {}).definitions[k]?).getD 0)) ∨
      rangeRoot R.parents (((R.entries[idx]?.getD {}).definitions[k]?).getD 0) = machineIndex .AX := by
  cases hi : (R.entries[idx]?.getD {}).definitions[k]? with
  | none => exact .inr (by rw [Option.getD_none, h0]; decide)
  | some i =>
      refine .inl ⟨_, ?_, k, i, hi, rfl⟩
      cases he : R.entries[idx]? with
      | none => rw [he] at hi; simp at hi
      | some e =>
          rw [Option.getD_some]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, ?_, by simp⟩)
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? he)

theorem splitLiveRanges_root0 {f : RTL.function} {types : RTLtyping.regenv} {R : RangeState}
    {P : IndexMap} {I : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges f types = .ok (R, P, I)) : rangeRoot R.parents 0 = 0 := by
  obtain ⟨e, -, -, hsr⟩ := EntryLiveRoots.splitLiveRanges_unfold h
  have hd := (SplitStable.splitRanges_stable f types I (compactIndices I) e).1
  rw [hsr] at hd
  exact BuiltinFacts.rangeRoot_self (Nat.le_zero.mp (hd 0))

theorem splitLiveRanges_paramsIn {f : RTL.function} {types : RTLtyping.regenv} {R : RangeState}
    {P : IndexMap} {I : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges f types = .ok (R, P, I)) :
    ∀ r ∈ f.fn_params, RootOf R P (rangeRoot R.parents ((P[regKey r]?).getD 0)) := by
  intro r hr
  obtain ⟨e, -, -, hsr⟩ := EntryLiveRoots.splitLiveRanges_unfold h
  obtain ⟨i, hi⟩ := AsmgenBuildXTL.splitRanges_params f types I (compactIndices I) e r hr
  rw [hsr] at hi
  rw [hi]
  exact ⟨P, List.mem_cons_self, _, i, hi, rfl⟩

/-- Moving the incoming parameters into their range roots. -/
theorem entry_mb {cfg : CompCert4Lean.Config.CompilerConfig} {V : Array Variable} {Root : Nat → Prop}
    {sg : signature} (T : Registers.reg → typ) {params : List Registers.reg} {g : Registers.reg → Nat}
    {locs : List Nat} (hu : ∀ r ∈ params, TyV V (g r) (T r) ∧ Root (g r))
    (hp : params.map T = proj_sig_args sg)
    (hlen : locs.length = (Conventions.loc_parameters cfg sg).length)
    (hl : ∀ i < (Conventions.loc_parameters cfg sg).length, ∃ l v,
      (Conventions.loc_parameters cfg sg)[i]? = some (.One l) ∧ locs[i]? = some v ∧
        fixedAt V v = some l) :
    ∀ p ∈ locs.zip (params.map g), MB V Root p.1 p.2 := by
  intro p hpm
  obtain ⟨i, h1, h2⟩ := mem_zip_idx hpm
  have hi : i < locs.length := (List.getElem?_eq_some_iff.mp h1).1
  obtain ⟨l, v, hL, hv, hfx⟩ := hl i (hlen ▸ hi)
  rw [h1] at hv; cases hv
  rw [List.getElem?_map] at h2
  cases hr : params[i]? with
  | none => rw [hr] at h2; cases h2
  | some r =>
      rw [hr] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      obtain ⟨l', ty, he, hty, hal⟩ := params_ty cfg sg hL
      cases he
      have hT : T r = ty := by
        have : (params.map T)[i]? = some (T r) := by rw [List.getElem?_map, hr]; rfl
        rw [hp, hty] at this
        exact (Option.some.inj this).symm
      rw [← h2]
      obtain ⟨hty', hroot⟩ := hu r (List.mem_of_getElem? hr)
      rcases hal with ⟨m, rfl⟩ | ⟨o, rfl⟩
      · exact MB.fromMR ⟨m, hfx⟩ (.inl hroot)
      · exact .inr (.inr (.inr (.inr ⟨_, _, _, hfx, hT ▸ hty'⟩)))

/-- **`buildXTL` emits only typed moves**, relative to its own variable table. -/
theorem buildXTL_mi {cfg : CompCert4Lean.Config.CompilerConfig} {f : RTL.function}
    {types : RTLtyping.regenv} {X : XFunction} {R : RangeState} {P : IndexMap}
    {I : Array (RTL.node × RTL.instruction)} (hwt : RTLtyping.wt_function cfg f types)
    (hsplit : splitLiveRanges f types = .ok (R, P, I))
    (h : buildXTL cfg f types = .ok X) :
    Prefix R.variables X.variables ∧
      ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, MI X.variables (RootOf R P) x := by
  have h0 := splitLiveRanges_root0 hsplit
  have hpin := splitLiveRanges_paramsIn hsplit
  unfold buildXTL at h
  simp only [bind, Except.bind] at h
  rw [hsplit] at h
  have hins := EntryBlockProof.splitLiveRanges_instructions hsplit
  have hT := BuiltinFacts.splitLiveRanges_types hsplit
  have hpr := AsmgenBuildXTL.splitLiveRanges_paramRoots hsplit
  have hV := XTLFixed.splitLiveRanges_ext hsplit
  simp only at hT hV h
  subst hins
  split at h
  · cases h
  rename_i w hw'
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨blocks, st⟩ := w
  let LI : Array XBlock → BuildState → Prop := fun arr s =>
    BInv s ∧ Prefix R.variables s.variables ∧ ∀ b ∈ arr, ∀ x ∈ b.instructions, MI s.variables (RootOf R P) x
  have hinit : LI #[] { variables := R.variables, fixedLocations := some fixedMachineLocations } :=
    ⟨XTLFixed.binv_init hV, Prefix.refl _, fun b hb => by simp at hb⟩
  have key := (AsmgenBuildXTL.H.bind (Q := LI) (S := fun arr s => Prefix R.variables s.variables ∧
    ∀ b ∈ arr, ∀ x ∈ b.instructions, MI s.variables (RootOf R P) x) ?_ ?_) _ _ _ hinit hw'
  · exact ⟨key.1, fun blk hb x hx => key.2 blk (Array.mem_toList_iff.mp hb) x hx⟩
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine AsmgenBuildXTL.forIn'_h LI _ _ _ ?_
    intro idx hidx arr
    have hlt : idx < (PTree.elements f.fn_code).toArray.size := by
      simp [List.mem_range'_1] at hidx; exact hidx
    have hmem : ((PTree.elements f.fn_code).toArray[idx]'hlt) ∈ PTree.elements f.fn_code := by
      simp
    have hget := PTree.elements_complete_proof _ _ _ hmem
    refine AsmgenBuildXTL.H.bind (Q := fun code s => LI arr s ∧ ∀ x ∈ code, MI s.variables (RootOf R P) x)
      ?_ fun code => ?_
    · intro s code s' ⟨hb, hp, hc⟩ hm
      have hP : Prefix s.variables s'.variables := by
        have := XTLFixed.pres_unfold.mp (BuiltinFacts.pre_makeBlock s.variables cfg f.fn_sig types R _ _) s
          ⟨⟨_, (hb.choose_spec.1)⟩, Extends.refl _⟩ code s' hm
        exact ⟨this.2.1, this.2.2⟩
      have hb' : BInv s' :=
        XTLFixed.pres_unfold.mp (XTLFixed.pres_makeBlock cfg f.fn_sig types R _ _) s hb code s' hm
      exact ⟨⟨hb', hp.trans hP, fun b hb x hx => (hc b hb x hx).mono hP⟩,
        makeBlock_mi _ (hwt.wt_instrs _ _ hget) (AsmgenBuildXTL.roots_of hT idx) (rootOf_defs h0 idx) hb hp hm⟩
    · exact AsmgenBuildXTL.h_pure fun s ⟨hI, hc⟩ => ⟨_, rfl, hI.1, hI.2.1, fun b hb => by
        rcases Array.mem_push.mp hb with hb | rfl
        · exact hI.2.2 b hb
        · exact hc⟩
  · intro arr
    split
    · intro s b s' hI h
      obtain ⟨ls, s1, h1, h⟩ := run_bind h
      obtain ⟨code, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨hlen, hp1, hb1, hls⟩ := run_fixedPairs _ hI.1 h1
      have hm := entry_mb (Root := RootOf R P) types
        (fun r hr => ⟨tyV_un (((hpr r hr).mono hI.2.1).mono hp1), hpin r hr⟩)
        hwt.wt_params hlen hls
      obtain ⟨hp2, hc2⟩ := parallel_mi h2 hm
      refine ⟨(hI.2.1.trans hp1).trans hp2, fun b hb => ?_⟩
      rcases Array.mem_push.mp hb with hb | rfl
      · obtain ⟨b0, hb0, _, hi⟩ := ShapeMatching.mem_modify_same (g := fun first =>
          { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
        rw [hi]
        exact fun x hx => ((hI.2.2 b0 hb0 x hx).mono hp1).mono hp2
      · exact mem_two hc2 trivial
    · exact AsmgenBuildXTL.h_throw _ _ _

/-! ## The final function -/

section
open BudgetAnnotation KeyTypesStart KeyTypesMoves

theorem info_of_ext {V : Array Variable} {F : XFunction} (hext : XTLFixed.Ext V F.variables) {v : Nat}
    {x : Variable} (hx : V[v]? = some x) : variableInfo F v = x := by
  unfold variableInfo
  rw [hext.2.1 v (Array.getElem?_eq_some_iff.mp hx).1, hx]; rfl

theorem fixed_of_ext {V : Array Variable} {F : XFunction} (hext : XTLFixed.Ext V F.variables) {v : Nat}
    {l : loc} (hl : fixedAt V v = some l) : (variableInfo F v).fixed = some l := by
  unfold fixedAt at hl
  cases hx : V[v]? with
  | none => rw [hx] at hl; cases hl
  | some x => rw [hx] at hl; rw [info_of_ext hext hx]; exact hl

theorem mb_typed {V : Array Variable} {Root : Nat → Prop} {F : XFunction} {origin : Array (List Nat)}
    (hext : XTLFixed.Ext V F.variables)
    (hslot : ∀ z sl o ty, (variableInfo F z).fixed = some (.S sl o ty) → (variableInfo F z).type = ty)
    (hmach : ∀ z m, fixedAt V z = some (.R m) → (variableInfo F z).type = .Tany64)
    (hroot : ∀ d, Root d → isRoot origin d = true) {s d : Nat} (h : MB V Root s d) :
    MoveTyped origin F s d := by
  rcases h with ⟨ty, ⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩ | ⟨m, hm⟩ | ⟨⟨m, hm⟩, hr⟩ |
    ⟨sl, o, ty, ⟨x, hx, rfl⟩, hd⟩ | ⟨sl, o, ty, hs, ⟨y, hy, rfl⟩⟩
  · exact .inl (by rw [info_of_ext hext hx, info_of_ext hext hy, e])
  · exact .inr (.inl ⟨⟨m, fixed_of_ext hext hm⟩, hmach d m hm⟩)
  · exact .inr (.inr ⟨⟨m, fixed_of_ext hext hm⟩, hroot d hr⟩)
  · exact .inl (by rw [info_of_ext hext hx, hslot d _ _ _ (fixed_of_ext hext hd)])
  · exact .inl (by rw [info_of_ext hext hy, hslot s _ _ _ (fixed_of_ext hext hs)])

theorem mreg_type_any64 (m : mreg) : mreg_type m = .Tany64 := by cases m <;> rfl

/-- **Every move of the initial XTL is typed.** -/
theorem movesTyped (cfg : CompCert4Lean.Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) : MovesTyped cfg context f := by
  intro t origin ht ho i b hb x hx
  obtain ⟨types, I, htypes, hsplit, hbuild, -, -⟩ := ShapeWebsProof.trace_parts ht
  have hwt := RTLtyping.type_function_correct cfg f types htypes
  obtain ⟨hpre, hmi⟩ := buildXTL_mi hwt hsplit hbuild
  have hV := XTLFixed.splitLiveRanges_ext hsplit
  obtain ⟨hinj, hmv⟩ := XTLFixed.buildXTL_binv hbuild
  have hext : XTLFixed.Ext t.initial.variables t.function.variables := by
    rcases (TraceConflicts.trace_final ht).1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, XTLFixed.eliminateDeadCode_vars]; exact XTLFixed.Ext.refl _
    · have := XTLFixed.insertSpills_ext hs
      rw [XTLFixed.eliminateDeadCode_vars] at this
      exact this
  have hmach : ∀ z m, fixedAt t.initial.variables z = some (.R m) →
      (variableInfo t.function z).type = .Tany64 := by
    intro z m hz
    have hzm : z = machineIndex m := hinj z _ _ hz (hmv m).2
    subst hzm
    have hlt : machineIndex m < XTLFixed.initialVars.size := by
      have := (List.getElem?_eq_some_iff.mp (XTLFixed.all_mregs_machineIndex m)).1
      simpa [XTLFixed.initialVars] using this
    have h0 : XTLFixed.initialVars[machineIndex m]? =
        some { type := mreg_type m, fixed := some (.R m) } := by
      simp [XTLFixed.initialVars, XTLFixed.all_mregs_machineIndex]
    have h1 : t.initial.variables[machineIndex m]? = some { type := mreg_type m, fixed := some (.R m) } := by
      rw [hpre.2 _ (Nat.lt_of_lt_of_le hlt hV.1), hV.2.1 _ hlt, h0]
    rw [info_of_ext hext h1]
    exact mreg_type_any64 m
  have hroot : ∀ d, RootOf t.ranges t.parameters d → isRoot origin d = true := by
    rintro d ⟨m, hm, k, j, hk, rfl⟩
    have := ElimOperandsProof.origin_key ht ho hm hk
    unfold isRoot
    cases hl : (origin[rangeRoot t.ranges.parents j]?.getD []) with
    | nil => rw [hl] at this; cases this
    | cons _ _ => rfl
  have hx' := hmi b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) x hx
  have hslot := KeyTypesFacts.trace_fixedType ht
  cases x <;> simp only [MI] at hx' <;> simp only [MovesOK]
  · exact mb_typed hext hslot hmach hroot hx'
  · exact fun p hp => mb_typed hext hslot hmach hroot (hx' p hp)

end

end CompCert4Lean.Allocator.Complete.KeyTypesMovesProof
