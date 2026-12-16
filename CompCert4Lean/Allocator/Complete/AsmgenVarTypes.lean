import CompCert4Lean.Allocator.Complete.RangeVarTypes
import CompCert4Lean.Allocator.Complete.AsmgenFinalCF
import CompCert4Lean.Allocator.Complete.FixedTypes

/-!
# Variable types and fixed slots of the allocator's XTL

`VT cfg sig V`: every unfixed variable of `V` has a type other than `Tany32`, and every fixed slot
is a valid non-`Local` slot of a type other than `Tany32`. `buildXTL_vt` proves it for
`buildXTL`'s output under `NoAny32`; spill rounds keep it (`vt_of_tyOK`).
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenVarTypes

open CompCert4Lean.Allocator.Complete XTLFixed AsmgenReady AsmgenEmission AsmgenNoAny32
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-! ## Calling-convention slots -/

theorem modulo_of_divide {a o : Z} (hpos : 0 < intOfZ a) (h : ZArith.BinInt.Z.divide a o) :
    ZArith.BinInt.Z.modulo o a = ZArith.BinInt.Z.Z0 := by
  obtain ⟨k, rfl⟩ := h
  have h0 : intOfZ ZArith.BinInt.Z.Z0 = 0 := by decide
  have e : ZArith.BinInt.Z.mul a k = ZArith.BinInt.Z.add ZArith.BinInt.Z.Z0 (ZArith.BinInt.Z.mul k a) := by
    apply intOfZ_injective
    simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.mul, intOfZ_zOfInt, h0, Int.zero_add, Int.mul_comm]
  rw [e, ZArith.BinInt.Z.modulo_add_mul]
  refine ZArith.BinInt.Z.mod_small _ _ ⟨?_, ?_⟩
  · change intOfZ ZArith.BinInt.Z.Z0 ≤ intOfZ ZArith.BinInt.Z.Z0; exact Int.le_refl _
  · change intOfZ ZArith.BinInt.Z.Z0 < _; omega

open CompCert4Lean.X86.Conventions1 in
theorem elf64_slotType : ∀ (tys : List typ) (ir fr ofs : Z) (i : Nat) (sl : slot) (o : Z) (t : typ),
    (loc_arguments_elf64 tys ir fr ofs)[i]? = some (.One (.S sl o t)) → tys[i]? = some t
  | [], _, _, _, i, _, _, _, h => by simp [loc_arguments_elf64] at h
  | ty :: tys, ir, fr, ofs, i, sl, o, t, h => by
      simp only [loc_arguments_elf64] at h
      split at h <;> split at h <;>
        (rcases i with _ | i
         · simp only [List.getElem?_cons_zero, Option.some.injEq, rpair.One.injEq, loc.S.injEq,
             reduceCtorEq] at h
           all_goals (first | (obtain ⟨-, -, rfl⟩ := h; rfl) | exact h.elim)
         · simp only [List.getElem?_cons_succ] at h
           simpa using elf64_slotType tys _ _ _ i sl o t h)

theorem proj_ne {x : xtype} (h : x ≠ .Xany32) : proj_xtype x ≠ .Tany32 := by
  cases x <;> simp_all [proj_xtype, Tptr] <;> decide

theorem args_slot (cfg : Config.CompilerConfig) (hw : X86_64.Archi.win64 cfg = false) (sg : signature)
    {sl : slot} {o : Z} {t : typ} (hm : .One (.S sl o t) ∈ X86.Conventions1.loc_arguments cfg sg) :
    sl = .Outgoing ∧ 0 ≤ intOfZ o ∧ ZArith.BinInt.Z.divide (typealign t) o ∧
      (SigNoAny32 sg → t ≠ .Tany32) := by
  have ha := X86.Conventions1.loc_arguments_acceptable cfg sg _ hm
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  have hty : (proj_sig_args sg)[i]? = some t := by
    unfold X86.Conventions1.loc_arguments at hi
    simp only [show X86_64.Archi.ptr64 = true from rfl, hw, ite_true, Bool.false_eq_true, ite_false] at hi
    exact elf64_slotType _ _ _ _ i sl o t hi
  cases sl with
  | Local | Incoming => exact ha.elim
  | Outgoing =>
      refine ⟨rfl, ha.1, ha.2, fun hs ht => ?_⟩
      simp only [proj_sig_args, List.getElem?_map, Option.map_eq_some_iff] at hty
      obtain ⟨x, hx, rfl⟩ := hty
      exact proj_ne (hs x (List.mem_of_getElem? hx)) ht

/-- Unfold the private helpers of `slot_valid`. -/
local macro "unfold_private" : tactic => `(tactic| run_tac
    Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
      let target ← goal.getType
      let target' ← Lean.Meta.transform target (pre := fun e => do
        match e.getAppFn.constName? with
        | some name =>
            if Lean.Name.isPrefixOf `_private name then
              let e' ← Lean.Meta.withTransparency .all <| Lean.Meta.whnf e
              return Lean.TransformStep.done e'
            else
              return Lean.TransformStep.continue
        | none => return Lean.TransformStep.continue)
      let goal ← Lean.Meta.withTransparency .all <| goal.change target'
      return [goal])

theorem regs_mem {l : loc} : ∀ {L : List (rpair loc)}, .One l ∈ L → l ∈ regs_of_rpairs L
  | [], h => by cases h
  | p :: L, h => by
      simp only [regs_of_rpairs, List.mem_append]
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl (by simp [regs_of_rpair])
      · exact .inr (regs_mem h)

theorem slot_valid_out (cfg : Config.CompilerConfig) (f : Linear.function) {o : Z} {t : typ}
    (h0 : 0 ≤ intOfZ o) (hd : ZArith.BinInt.Z.divide (typealign t) o) :
    Lineartyping.slot_valid cfg f .Outgoing o t = true := by
  unfold Lineartyping.slot_valid
  unfold_private
  simp only [Bool.and_eq_true]
  constructor
  · generalize hle : CompCert4Lean.Lib.Coqlib.zle ZArith.BinInt.Z.Z0 o = d
    cases d with
    | left hp => rfl
    | right hp =>
        change intOfZ o < intOfZ _ at hp
        have : intOfZ ZArith.BinInt.Z.Z0 = 0 := by decide
        omega
  generalize hz : CompCert4Lean.Lib.Coqlib.zeq (ZArith.BinInt.Z.modulo o (typealign t)) ZArith.BinInt.Z.Z0 = d
  cases d with
  | left hp => rfl
  | right hp => exact False.elim (hp (modulo_of_divide (AsmgenFinalCF.typealign_pos t) hd))

theorem slot_valid_inc (cfg : Config.CompilerConfig) (f : Linear.function) {o : Z} {t : typ}
    (hm : loc.S .Incoming o t ∈ regs_of_rpairs (Conventions.loc_parameters cfg f.fn_sig))
    (hd : ZArith.BinInt.Z.divide (typealign t) o) :
    Lineartyping.slot_valid cfg f .Incoming o t = true := by
  unfold Lineartyping.slot_valid
  unfold_private
  simp only [Bool.and_eq_true]
  constructor
  · split
    · rfl
    · rename_i hp _; exact False.elim (hp hm)
  · generalize hz : CompCert4Lean.Lib.Coqlib.zeq (ZArith.BinInt.Z.modulo o (typealign t)) ZArith.BinInt.Z.Z0 = d
    cases d with
    | left hp => rfl
    | right hp => exact False.elim (hp (modulo_of_divide (AsmgenFinalCF.typealign_pos t) hd))

/-! ## The invariant -/

/-- A fixed location the colouring may keep. -/
def GoodFixed (cfg : Config.CompilerConfig) (sig : signature) : loc → Prop
  | .R _ => True
  | .S sl o ty => sl ≠ .Local ∧ ty ≠ .Tany32 ∧
      Lineartyping.slot_valid cfg (sigShell sig) sl o ty = true

/-- Unfixed variables are not `Tany32`; fixed slots are good. -/
def VT (cfg : Config.CompilerConfig) (sig : signature) (V : Array Variable) : Prop :=
  ∀ (i : Nat) (y : CompCert4Lean.Allocator.Complete.Variable), V[i]? = some y →
    (y.fixed = none → y.type ≠ .Tany32) ∧ ∀ l, y.fixed = some l → GoodFixed cfg sig l

theorem args_good (cfg : Config.CompilerConfig) (hw : X86_64.Archi.win64 cfg = false) (sig sg : signature)
    (hs : SigNoAny32 sg) : ∀ l, .One l ∈ X86.Conventions1.loc_arguments cfg sg → GoodFixed cfg sig l := by
  intro l hl
  cases l with
  | R _ => trivial
  | S sl o t =>
      obtain ⟨rfl, h0, hd, ht⟩ := args_slot cfg hw sg hl
      exact ⟨by decide, ht hs, slot_valid_out cfg _ h0 hd⟩

theorem params_good (cfg : Config.CompilerConfig) (hw : X86_64.Archi.win64 cfg = false) (sig : signature)
    (hs : SigNoAny32 sig) : ∀ l, .One l ∈ Conventions.loc_parameters cfg sig → GoodFixed cfg sig l := by
  intro l hl
  have hreg := regs_mem hl
  simp only [Conventions.loc_parameters, List.mem_map] at hl
  obtain ⟨p, hp, hpe⟩ := hl
  cases p with
  | Twolong _ _ => cases hpe
  | One l' =>
      simp only [map_rpair, rpair.One.injEq] at hpe
      subst hpe
      cases l' with
      | R r => trivial
      | S sl o t =>
          obtain ⟨rfl, h0, hd, ht⟩ := args_slot cfg hw sig hp
          exact ⟨by decide, ht hs, slot_valid_inc cfg (sigShell sig) hreg hd⟩

theorem vt_push {cfg : Config.CompilerConfig} {sig : signature} {V : Array Variable} (h : VT cfg sig V)
    (x : CompCert4Lean.Allocator.Complete.Variable) (hu : x.fixed = none → x.type ≠ .Tany32)
    (hf : ∀ l, x.fixed = some l → GoodFixed cfg sig l) : VT cfg sig (V.push x) := by
  intro i y hi
  rw [Array.getElem?_push] at hi
  split at hi
  · cases hi; exact ⟨hu, hf⟩
  · exact h i y hi

/-! ## Through `buildXTL` -/

section
variable (cfg : Config.CompilerConfig) (sig : signature)

def J (s : BuildState) : Prop := BInv s ∧ VT cfg sig s.variables

theorem pres_fixedJ (l : loc) (hl : GoodFixed cfg sig l) : Pres (J cfg sig) (fixed l) := by
  unfold Pres
  intro s hs a s' h
  refine ⟨?_, ?_⟩
  · have := pres_fixed l; unfold Pres at this; exact this s hs.1 a s' h
  · rcases FixedTypes.fixed_vars l s hs.1 h with h1 | h1 <;> rw [h1]
    · exact hs.2
    · exact vt_push hs.2 _ (fun he => by cases he) (fun l' he => by cases he; exact hl)

theorem pres_freshJ (t : typ) (ht : t ≠ .Tany32) : Pres (J cfg sig) (fresh t) := by
  have hb := pres_fresh t
  unfold Pres at hb ⊢
  intro s hs a s' h
  refine ⟨hb s hs.1 a s' h, ?_⟩
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  exact vt_push hs.2 _ (fun _ => ht) (fun l he => by cases he)

theorem pres_fixedPairsJ (L : List (rpair loc)) (hL : ∀ l, .One l ∈ L → GoodFixed cfg sig l) :
    Pres (J cfg sig) (fixedPairs L) := by
  unfold fixedPairs
  suffices ∀ L' : List (rpair loc), (∀ p ∈ L', p ∈ L) → Pres (J cfg sig) (L'.mapM fun
      | .One location => fixed location
      | .Twolong _ _ => throw "split-long calling convention is outside the x86-64 profile") from
    this L (fun _ h => h)
  intro L' hsub
  induction L' with
  | nil => simpa [List.mapM_nil] using pres_pure (J cfg sig) ([] : List Nat)
  | cons p L' ih =>
      rw [List.mapM_cons]
      refine pres_bind ?_ fun b => pres_bind (ih fun q hq => hsub q (.tail _ hq)) fun _ => pres_pure _ _
      split
      · exact pres_fixedJ cfg sig _ (hL _ (hsub _ (.head _)))
      · exact pres_throw _ _

theorem pres_resultLocationJ (sg : signature) : Pres (J cfg sig) (resultLocation sg) := by
  unfold resultLocation; split
  · exact pres_pure _ _
  · exact pres_throw _ _

theorem pres_parallelJ (a b : List Nat) : Pres (J cfg sig) (parallel a b) := by
  unfold parallel
  have tail : ∀ u : PUnit, Pres (J cfg sig) (match a, b with
      | [], [] => pure []
      | [_], [_] => liftM (moveList a b)
      | _, _ => do
        let x ← fresh Tint
        let y ← fresh Tfloat
        pure [XInstruction.parmove a b x y] : BuildM (List XInstruction)) := by
    intro _
    split
    · exact pres_pure _ _
    · exact pres_monadLift _ _
    · exact pres_bind (pres_freshJ cfg sig _ (by decide)) fun _ =>
        pres_bind (pres_freshJ cfg sig _ (by decide)) fun _ => pres_pure _ _
  dsimp only
  split
  · exact tail PUnit.unit
  · exact pres_bind (pres_throw _ _) tail

theorem pres_makeBlockJ (hw : X86_64.Archi.win64 cfg = false) sg types ranges info
    (ins : RTL.instruction) (hty : ∀ r, types r ≠ .Tany32)
    (hc : ∀ csg ros args res s, ins = .Icall csg ros args res s → SigNoAny32 csg)
    (ht : ∀ csg ros args, ins = .Itailcall csg ros args → SigNoAny32 csg) :
    Pres (J cfg sig) (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  repeat (first
    | (intro _)
    | (dsimp only)
    | (with_reducible apply pres_freshJ; first | decide | exact hty _)
    | (with_reducible apply pres_fixedPairsJ
       exact args_good cfg hw sig _ (by first | exact hc _ _ _ _ _ rfl | exact ht _ _ _ rfl))
    | with_reducible apply pres_resultLocationJ
    | with_reducible apply pres_parallelJ
    | with_reducible apply pres_monadLift
    | with_reducible apply pres_lift
    | with_reducible apply pres_throw
    | with_reducible apply pres_pure
    | with_reducible apply pres_bind
    | with_reducible apply pres_ite
    | split)

end

open CompCert4Lean.Lib.Maps in
theorem buildXTL_vt {cfg : Config.CompilerConfig} (hw : X86_64.Archi.win64 cfg = false)
    {src : RTL.function} {types : RTLtyping.regenv} {f : XFunction}
    (h : buildXTL cfg src types = .ok f) (hty : ∀ r, types r ≠ .Tany32) (hsig : SigNoAny32 src.fn_sig)
    (hcall : ∀ pc sg ros args, (∃ res s, PTree.get pc src.fn_code = some (.Icall sg ros args res s)) ∨
      PTree.get pc src.fn_code = some (.Itailcall sg ros args) → SigNoAny32 sg) :
    VT cfg src.fn_sig f.variables := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  have hvt0 := RangeVarTypes.splitLiveRanges_vt hr
  have hins := EntryBlockProof.splitLiveRanges_instructions hr
  subst hins
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  have h0 : J cfg src.fn_sig { variables := R.variables, fixedLocations := some fixedMachineLocations } := by
    refine ⟨binv_init hV, fun i y hi => ⟨fun hf => ?_, fun l hl => ?_⟩⟩
    · obtain ⟨r, hr⟩ := hvt0 i y hi hf
      rw [hr]; exact hty r
    · have hfa : fixedAt R.variables i = some l := by unfold fixedAt; rw [hi]; exact hl
      rw [fixedAt_ext hV, fixedAt_initialVars] at hfa
      obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hfa
      trivial
  have key : ∀ m : BuildM (Array XBlock), Pres (J cfg src.fn_sig) m →
      m.run { variables := R.variables, fixedLocations := some fixedMachineLocations } = .ok a →
      J cfg src.fn_sig a.2 := fun m hm hx => by unfold Pres at hm; exact hm _ h0 _ _ hx
  have hb : J cfg src.fn_sig a.2 := by
    refine key _ ?_ hx
    refine pres_bind ?_ fun _ => ?_
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine pres_forIn' _ _ _ fun idx hidx _ => ?_
      have hlt : idx < (PTree.elements src.fn_code).toArray.size := by
        simp [List.mem_range'_1] at hidx; exact hidx
      have hmem : ((PTree.elements src.fn_code).toArray[idx]'hlt) ∈ PTree.elements src.fn_code := by
        simp
      have hget := PTree.elements_complete_proof _ _ _ hmem
      refine pres_bind (pres_makeBlockJ cfg src.fn_sig hw _ _ _ _ _ hty ?_ ?_) fun _ => pres_pure _ _
      · intro csg ros args res s he
        exact hcall _ csg ros args (.inl ⟨res, s, he ▸ hget⟩)
      · intro csg ros args he
        exact hcall _ csg ros args (.inr (he ▸ hget))
    · repeat (first
        | (intro _)
        | (dsimp only)
        | (with_reducible apply pres_fixedPairsJ; exact params_good cfg hw _ hsig)
        | with_reducible apply pres_parallelJ
        | with_reducible apply pres_throw
        | with_reducible apply pres_pure
        | with_reducible apply pres_bind
        | split)
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact hb.2

/-! ## Through spill rounds -/

theorem vt_of_tyOK {cfg : Config.CompilerConfig} {sig : signature} {V0 V : Array Variable}
    (h0 : VT cfg sig V0) (hT : AsmgenSpill.FixTy V0) (hV : Ext V0 V) (hty : AsmgenSpill.TyOK V0 V) :
    VT cfg sig V := by
  have hTV := hT.ext hV
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro y hi
    by_cases hlt : i < V0.size
    · rw [hV.2.1 i hlt] at hi; exact h0 i y hi
    · have hf : y.fixed = none := hV.2.2 i y (by omega) hi
      refine ⟨fun _ => ?_, fun l hl => by rw [hf] at hl; cases hl⟩
      obtain ⟨j, hj, z, hz, hn, he⟩ := hty i y hi (by omega)
      rw [he]
      cases hzf : z.fixed with
      | none => exact (ih j hj z hz).1 hzf
      | some l =>
          cases l with
          | R m => exact absurd hzf (hn m)
          | S sl o ty =>
              rw [hTV j z hz sl o ty hzf]
              exact ((ih j hj z hz).2 _ hzf).2.1

end CompCert4Lean.Allocator.Complete.AsmgenVarTypes
