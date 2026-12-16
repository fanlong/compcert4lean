import CompCert4Lean.Allocator.Complete.BuiltinFitsPipeline
import CompCert4Lean.Allocator.Complete.ColorabilityProof

/-!
# Counting the registers a builtin needs

Facts behind the builtin part of the colorability argument:

* `cover_operands`: any assignment of leaves to the operands of a builtin that sends pinned
  positions to their machine register and is a function of the RTL register on unpinned
  positions uses, among the leaves satisfying a predicate `Comp` that only holds of pool
  registers of class `c` and of unpinned operands of class `c`, at most `operandDemand` leaves.
* `fits_at`: `builtinFits` gives the demand inequality at each builtin needing registers.
* `mem_registerPool`, `cover_clobbers`, `cover_clobbers_class`: destroyed registers counted
  against the pool or against all registers of a class.
-/

namespace CompCert4Lean.Allocator.Complete.D1Builtin

open CompCert4Lean
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Allocator.Complete.Colorability (reservedAdmissible regEqual_iff)

/-! ## Machine indices -/

theorem all_mregs_machineIndex' (m : mreg) : all_mregs[machineIndex m]? = some m := by
  cases m <;> rfl

theorem machineIndex_inj {m m' : mreg} (h : machineIndex m = machineIndex m') : m = m' := by
  have h1 := all_mregs_machineIndex' m
  rw [h, all_mregs_machineIndex' m'] at h1
  exact (Option.some.inj h1).symm

/-! ## Positional constraints -/

theorem mem_unpinned :
    ∀ (rs : List Registers.reg) (cs : List (Option mreg)) (i : Nat) (r : Registers.reg),
      rs[i]? = some r → (∀ m, cs[i]? ≠ some (some m)) → r ∈ unpinnedRegisters rs cs
  | [], _, _, _, h, _ => by simp at h
  | r0 :: rs, [], i, r, h, _ => by
      simp only [unpinnedRegisters]
      exact List.mem_of_getElem? h
  | r0 :: rs, c :: cs, 0, r, h, hu => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h hu
      subst h
      cases c with
      | none => simp [unpinnedRegisters]
      | some m => exact absurd rfl (hu m)
  | r0 :: rs, c :: cs, i + 1, r, h, hu => by
      simp only [List.getElem?_cons_succ] at h hu
      have ih := mem_unpinned rs cs i r h hu
      cases c with
      | none => simp [unpinnedRegisters, ih]
      | some m => simpa [unpinnedRegisters] using ih

theorem mem_pinned :
    ∀ (rs : List Registers.reg) (cs : List (Option mreg)) (i : Nat) (r : Registers.reg) (m : mreg),
      rs[i]? = some r → cs[i]? = some (some m) → m ∈ pinnedRegisters rs cs
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | r0 :: rs, c :: cs, 0, r, m, _, hc => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      simp [pinnedRegisters]
  | r0 :: rs, c :: cs, i + 1, r, m, h, hc => by
      simp only [List.getElem?_cons_succ] at h hc
      have ih := mem_pinned rs cs i r m h hc
      simp [pinnedRegisters, ih]

/-! ## Operand counting -/

theorem cover_operands (context : AllocationContext) (T : RTLtyping.regenv) (c : Nat)
    (rs : List Registers.reg) (cs : List (Option X86.Machregs.mreg)) (ws : List Nat) (Comp : Nat → Prop)
    (hlen : ws.length = rs.length)
    (hpin : ∀ (i : Nat) (w : Nat) (m : mreg), ws[i]? = some w → cs[i]? = some (some m) → w = machineIndex m)
    (hunp : ∀ (i : Nat) (w : Nat) (r : Registers.reg), ws[i]? = some w → rs[i]? = some r → (∀ m, cs[i]? ≠ some (some m)) →
      Comp w → registerClass (T r) = c)
    (hfun : ∀ (i k : Nat) (w w' : Nat) (r : Registers.reg), ws[i]? = some w → ws[k]? = some w' → rs[i]? = some r → rs[k]? = some r →
      (∀ m, cs[i]? ≠ some (some m)) → (∀ m, cs[k]? ≠ some (some m)) → w = w')
    (hpool : ∀ m : mreg, Comp (machineIndex m) → m ∈ registerPool context c) :
    ∃ W : List Nat, W.length ≤ operandDemand context T c rs cs ∧ ∀ w ∈ ws, Comp w → w ∈ W := by
  classical
  -- the leaf of an unpinned register
  let P : Registers.reg → Nat → Prop := fun r w =>
    ∃ i : Nat, ws[i]? = some w ∧ rs[i]? = some r ∧ ∀ m, cs[i]? ≠ some (some m)
  let g : Registers.reg → Nat := fun r => if h : ∃ w, P r w then Classical.choose h else 0
  let U := ((unpinnedRegisters rs cs).filter fun r => registerClass (T r) == c).eraseDups
  let Q := (registerPool context c).filter fun r =>
    (pinnedRegisters rs cs).any (regEqual r)
  refine ⟨U.map g ++ Q.map machineIndex, ?_, ?_⟩
  · simp only [List.length_append, List.length_map, operandDemand, classDemand, U, Q,
      Nat.le_refl]
  · intro w hw hc
    obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hw
    have hwi' : ws[i]? = some w := by rw [List.getElem?_eq_getElem hi, hwi]
    have hri : i < rs.length := hlen ▸ hi
    have hrs : rs[i]? = some rs[i] := List.getElem?_eq_getElem hri
    rw [List.mem_append]
    by_cases hp : ∃ m, cs[i]? = some (some m)
    · obtain ⟨m, hm⟩ := hp
      right
      have hwm := hpin i w m hwi' hm
      subst hwm
      refine List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hpool m hc, ?_⟩, rfl⟩
      exact List.any_eq_true.mpr ⟨m, mem_pinned rs cs i _ m hrs hm, (regEqual_iff m m).mpr rfl⟩
    · have hu : ∀ m, cs[i]? ≠ some (some m) := fun m h => hp ⟨m, h⟩
      left
      have hcls := hunp i w _ hwi' hrs hu hc
      have hP : ∃ w', P rs[i] w' := ⟨w, i, hwi', hrs, hu⟩
      refine List.mem_map.mpr ⟨rs[i], ?_, ?_⟩
      · simp only [U]
        rw [List.mem_eraseDups]
        exact List.mem_filter.mpr ⟨mem_unpinned rs cs i _ hrs hu, by simp [hcls]⟩
      · simp only [g, hP, ↓reduceDIte]
        obtain ⟨k, hk1, hk2, hk3⟩ := Classical.choose_spec hP
        exact (hfun i k w _ _ hwi' hk1 hrs hk2 hu hk3).symm

/-! ## The demand inequality at a builtin -/

theorem fits_at {context : AllocationContext} {types : RTLtyping.regenv} {source : RTL.function}
    (h : builtinFits context types source = true) {pc : Lib.Maps.PTree.elt}
    {ef : Common.AST.external_function} {ra : List (Common.AST.builtin_arg Registers.reg)}
    {rr : Common.AST.builtin_res Registers.reg} {s : RTL.node}
    (hget : Lib.Maps.PTree.get pc source.fn_code = some (.Ibuiltin ef ra rr s))
    (hn : builtinNeedsRegisters ef = true) {c : Nat} (hc : c = 0 ∨ c = 1) :
    max (operandDemand context types c (Common.AST.params_of_builtin_args ra) (builtinConstraints ef).1)
        (operandDemand context types c (Common.AST.params_of_builtin_res rr) (builtinConstraints ef).2) +
      ((registerPool context c).filter fun r => (X86.Machregs.destroyed_by_builtin ef).any (regEqual r)).length ≤
      (registerPool context c).length := by
  unfold builtinFits builtinOverflow at h
  rw [Option.isNone_iff_eq_none, List.findSome?_eq_none_iff] at h
  have hmem := PTree.elements_correct_proof source.fn_code pc hget
  have h1 := h _ hmem
  simp only [hn, ite_true] at h1
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 c (by rcases hc with rfl | rfl <;> simp)
  simp only [builtinDemand] at h2
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false, gt_iff_lt, Nat.not_lt] at h2
  exact h2

/-! ## Pool membership and clobbers -/

theorem mem_registerPool {context : AllocationContext} {m : mreg} {c : Nat}
    (hcls : machineClass m = c) (hres : context.reserved.any (regEqual m) = false)
    (hfp : m ≠ .FP0) : m ∈ registerPool context c := by
  subst hcls
  simp only [registerPool, preferredRegisters, remainingRegisters, available, List.mem_append,
    List.mem_filter, hres, Bool.not_false, and_true]
  cases m <;> first | exact absurd rfl hfp | simp [machineClass, integerPreferred,
    integerRemaining, floatRegisters]

theorem cover_clobbers (context : AllocationContext) (D : List mreg) (c : Nat) :
    ∃ W : List Nat, W.length ≤ ((registerPool context c).filter fun r => D.any (regEqual r)).length ∧
      ∀ m ∈ D, machineClass m = c → context.reserved.any (regEqual m) = false → m ≠ .FP0 →
        machineIndex m ∈ W := by
  refine ⟨((registerPool context c).filter fun r => D.any (regEqual r)).map machineIndex,
    by simp, ?_⟩
  intro m hm hcls hres hfp
  refine List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨mem_registerPool hcls hres hfp, ?_⟩, rfl⟩
  exact List.any_eq_true.mpr ⟨m, hm, (regEqual_iff m m).mpr rfl⟩

/-- All machine registers of class `c`. -/
def classRegisters (c : Nat) : List mreg := all_mregs.filter (machineClass · == c)

theorem all_mregs_nodup : all_mregs.Nodup := by decide

theorem classRegisters_nodup (c : Nat) : (classRegisters c).Nodup :=
  all_mregs_nodup.filter _

theorem mem_classRegisters {m : mreg} {c : Nat} : m ∈ classRegisters c ↔ machineClass m = c := by
  simp [classRegisters, List.mem_filter, all_mregs_complete m]

theorem cover_clobbers_class (context : AllocationContext) (D : List mreg) (c : Nat) :
    ∃ W : List Nat, W.length ≤ ((classRegisters c).filter fun r =>
        D.any (regEqual r) && !context.reserved.any (regEqual r)).length ∧
      ∀ m ∈ D, machineClass m = c → context.reserved.any (regEqual m) = false →
        machineIndex m ∈ W := by
  refine ⟨((classRegisters c).filter fun r =>
    D.any (regEqual r) && !context.reserved.any (regEqual r)).map machineIndex, by simp, ?_⟩
  intro m hm hcls hres
  refine List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨mem_classRegisters.mpr hcls, ?_⟩, rfl⟩
  simp only [hres, Bool.not_false, Bool.and_true]
  exact List.any_eq_true.mpr ⟨m, hm, (regEqual_iff m m).mpr rfl⟩

end CompCert4Lean.Allocator.Complete.D1Builtin
