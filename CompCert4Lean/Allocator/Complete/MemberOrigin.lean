import CompCert4Lean.Allocator.Complete.TempsDeadProof
import CompCert4Lean.Allocator.Complete.UnspillableOrigin
import CompCert4Lean.Allocator.Complete.LocalCompetitors
import CompCert4Lean.Allocator.Complete.SpillExpansion
import CompCert4Lean.Allocator.Complete.ShapeMatching

set_option autoImplicit false

/-!
# Where unspillable members come from (I4–I6)

* `origVars` (I6a), `machine_lt` (I6b): the original instructions mention only original
  variables, and every machine register's variable is original.
* `unsp_origin` (I5): an unspillable variable of a spill round is fresh or the scratch of an
  original parallel move.
* `scratch_local` (I4): a parallel move's scratch is local to the window of its expansion.

The scratch temporaries come from `parallel` in `buildXTL`. A block holds at most one parallel
move, at its head (`HP`), and its temporaries are fresh to that block (`buildXTL_fresh`). Dead-code
elimination keeps both facts. A spill round copies parallel moves unchanged
(`spillInstruction_codeP`), and its reloads and spills operate on fresh temporaries (`pr_spill_rf`).
-/

namespace CompCert4Lean.Allocator.Complete.MemberOrigin

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Allocator.Complete.TempsDead (temps others NoPar TQ tq_iff)
open CompCert4Lean.Allocator.Complete.SpillPreserve (CodeP Helpers erase)
open CompCert4Lean.Allocator.Complete.XTLFixed (Pres pres_bind pres_pure pres_throw pres_map pres_mapM
  pres_unfold)

/-- `u` is a scratch temporary of a parallel move of `O`. -/
def Scratch (O : XFunction) (u : Nat) : Prop :=
  ∃ (j : Nat) (b0 : XBlock) (pre : List XInstruction) (ss ds : List Nat) (it ft : Nat)
    (post : List XInstruction), O.blocks[j]? = some b0 ∧
    b0.instructions = pre ++ XInstruction.parmove ss ds it ft :: post ∧ (u = it ∨ u = ft)

/-! ## I6: original variables -/

section
variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction}

/-- **I6a.** -/
theorem origVars (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) :
    SpillExpansion.OrigVars (eliminateDeadCode initial L0).1 := by
  have hwt := RTLtyping.type_function_correct cfg source types htypes
  have hspec := Outcome.of_ok (buildXTL_spec cfg source types hwt) hinit
  obtain ⟨hwf, -, -⟩ := eliminateDeadCode_wf initial L0 hspec.1 hspec.2.1
  intro j b0 hb0 J hJ x hx
  have hmem : b0 ∈ (eliminateDeadCode initial L0).1.blocks.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb0
  exact ((hwf.2 b0 hmem).2 J hJ).1 x hx

/-- **I6b.** -/
theorem machine_lt (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) :
    ∀ m : X86.Machregs.mreg, machineIndex m < (eliminateDeadCode initial L0).1.variables.size := by
  intro m
  rw [XTLFixed.eliminateDeadCode_vars]
  exact ((XTLFixed.buildXTL_binv hinit).2 m).1

end

/-! ## A block holds at most one parallel move, at its head -/

/-- At most one instruction, then none with temporaries. -/
def HP (code : List XInstruction) : Prop :=
  ∃ P R, code = P ++ R ∧ P.length ≤ 1 ∧ NoPar R

theorem noPar_append {a b : List XInstruction} (ha : NoPar a) (hb : NoPar b) : NoPar (a ++ b) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact ha y hy
  · exact hb y hy

theorem noPar_single {y : XInstruction} (h : temps y = []) : NoPar [y] := by
  intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact h

theorem hp_of_noPar {code : List XInstruction} (h : NoPar code) : HP code :=
  ⟨[], code, rfl, by simp, h⟩

theorem hp_head {P R : List XInstruction} (hP : P.length ≤ 1) (hR : NoPar R) : HP (P ++ R) :=
  ⟨P, R, rfl, hP, hR⟩

/-- The parallel move of an `HP` block is its head. -/
theorem hp_split {code pre rest : List XInstruction} {J : XInstruction} (h : HP code)
    (hc : code = pre ++ J :: rest) (hJ : temps J ≠ []) : pre = [] ∧ NoPar rest := by
  obtain ⟨P, R, rfl, hP, hR⟩ := h
  rcases P with _ | ⟨a, _ | ⟨a', P⟩⟩
  · exfalso; apply hJ; apply hR; simp only [List.nil_append] at hc; rw [hc]; simp
  · cases pre with
    | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨rfl, hR⟩
    | cons p pre =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨-, rfl⟩ := hc
        exact absurd (hR J (by simp)) hJ
  · simp at hP

section Build
open ShapeMatching

theorem ret_moveList_np (a b : List Nat) :
    Ret (liftM (moveList a b) : BuildM _) NoPar :=
  ret_liftM fun _ h => TempsDead.nopar_moves h

theorem moveList_single_le {x y : Nat} {c : List XInstruction} (h : moveList [x] [y] = .ok c) :
    c.length ≤ 1 := by
  unfold moveList at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  all_goals cases h
  rw [show [x].zip [y] = [(x, y)] from rfl]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split <;> simp

theorem ret_parallel_le (a b : List Nat) : Ret (parallel a b) (fun r => r.length ≤ 1) := by
  unfold parallel
  simp only
  split
  · split
    · exact ret_pure (by simp)
    · rename_i x y
      exact ret_liftM fun _ h => moveList_single_le h
    · exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun _ _ => ret_pure (by simp)
  · exact Ret.bind (ret_throw _ (fun _ => False)) fun _ h => h.elim

theorem ret_parallel_single (x y : Nat) : Ret (parallel [x] [y]) NoPar := by
  unfold parallel
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte]
  exact ret_liftM fun _ h => TempsDead.nopar_moves h

theorem np_branch (s : RTL.node) : NoPar [XInstruction.branch s] := noPar_single rfl

theorem ret_makeBlock_hp (cfg : Config.CompilerConfig) (sg : signature) (types : RTLtyping.regenv)
    (ranges : RangeState) (info : RangeInfo) (i : RTL.instruction) :
    Ret (makeBlock cfg sg types ranges info i) HP := by
  unfold makeBlock
  simp only
  split
  · split
    next => exact ret_pure (hp_of_noPar (np_branch _))
    next =>
      exact Ret.bind (ret_moveList_np _ _) fun r hr =>
        ret_pure (hp_of_noPar (noPar_append hr (np_branch _)))
    next =>
      split
      · exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun p _ =>
            Ret.bind (ret_moveList_np _ _) fun r1 h1 => Ret.bind (ret_moveList_np _ _) fun r2 h2 =>
            ret_pure (hp_of_noPar (noPar_append (noPar_append (noPar_append h1 (noPar_single rfl)) h2)
              (np_branch _)))
      · exact Ret.bind (ret_any _) fun p _ =>
            Ret.bind (ret_moveList_np _ _) fun r1 h1 => Ret.bind (ret_moveList_np _ _) fun r2 h2 =>
            ret_pure (hp_of_noPar (noPar_append (noPar_append (noPar_append h1 (noPar_single rfl)) h2)
              (np_branch _)))
    next => exact ret_pure (hp_of_noPar (noPar_append (noPar_single rfl) (np_branch _)))
    next => exact ret_pure (hp_of_noPar (noPar_append (noPar_single rfl) (np_branch _)))
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun _ _ =>
        Ret.bind (ret_parallel_le _ _) fun r1 h1 => Ret.bind (ret_parallel_single _ _) fun r2 h2 =>
          ret_pure (by
            rw [List.append_assoc, List.append_assoc]
            exact hp_head h1 (noPar_append (noPar_single rfl) (noPar_append h2 (np_branch _))))
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel_le _ _) fun r1 h1 =>
        ret_pure (hp_head h1 (noPar_single rfl))
    next =>
      exact Ret.bind (ret_moveList_np _ _) fun r1 h1 => Ret.bind (ret_moveList_np _ _) fun r2 h2 =>
        ret_pure (hp_of_noPar (noPar_append (noPar_append (noPar_append h1 (noPar_single rfl)) h2)
          (np_branch _)))
    next => exact ret_pure (hp_of_noPar (noPar_single rfl))
    next => exact ret_pure (hp_of_noPar (noPar_single rfl))
    next => exact ret_pure (hp_of_noPar (noPar_single rfl))
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel_le _ _) fun r1 h1 =>
        ret_pure (hp_head h1 (noPar_single rfl))
  · exact ret_throw _ _

/-- **Every block of `buildXTL` is `HP`.** -/
theorem buildXTL_hp {cfg : Config.CompilerConfig} {f : RTL.function} {types : RTLtyping.regenv}
    {X : XFunction} (h : buildXTL cfg f types = .ok X) :
    ∀ (k : Nat) (b : XBlock), X.blocks[k]? = some b → HP b.instructions := by
  unfold buildXTL at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hv
  obtain ⟨ranges, params, ins⟩ := v
  split at h
  · cases h
  rename_i w hw
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro k b hb
  have hmem : b ∈ w.1 := Array.mem_of_getElem? hb
  refine (Ret.bind (P := fun arr : Array XBlock => ∀ b ∈ arr, HP b.instructions)
    (Q := fun arr : Array XBlock => ∀ b ∈ arr, HP b.instructions) ?_ ?_ _ _ _ hw) b hmem
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine (forIn'_ret (fun _ (arr : Array XBlock) => ∀ b ∈ arr, HP b.instructions) _ [] _ _ ?_
      (by simp)).mono fun _ h => h
    intro x hx arr pre harr
    simp only
    refine Ret.bind (ret_makeBlock_hp _ _ _ _ _ _) fun code hc => ret_pure ⟨_, rfl, ?_⟩
    intro b hb
    rcases Array.mem_push.mp hb with hb | rfl
    · exact harr b hb
    · exact hc
  · intro arr harr
    split
    · refine Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel_le _ _) fun code hc =>
        ret_pure fun b hb => ?_
      rcases Array.mem_push.mp hb with hb | rfl
      · obtain ⟨b0, hb0, -, hi⟩ := mem_modify_same (g := fun first =>
          { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
        rw [hi]; exact harr b0 hb0
      · exact hp_head hc (np_branch _)
    · exact ret_throw _ _

end Build

/-! ## Parallel-move temporaries of the original function -/

theorem erase_parmove {x y : XInstruction} (h : erase y = erase x) {ss ds : List Nat} {it ft : Nat}
    (hy : y = .parmove ss ds it ft) : x = y := by
  subst hy; cases x <;> simp_all [erase]

theorem temps_of_erase {x y : XInstruction} (h : erase y = erase x) : ∀ v ∈ temps y, v ∈ temps x := by
  intro v hv
  cases y with
  | parmove ss ds it ft => rw [erase_parmove h rfl]; exact hv
  | _ => simp [temps] at hv

theorem temps_nil_of_erase {x y : XInstruction} (h : erase y = erase x) (hx : temps x = []) :
    temps y = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    have := temps_of_erase h v hv; rw [hx] at this; cases this

theorem temps_elim (f : XFunction) (x : XInstruction) (A : IndexSet) (y : XInstruction)
    (h : y ∈ eliminateInstruction f x A) : ∀ v ∈ temps y, v ∈ temps x := by
  rcases SpillPreserve.eliminateInstruction_cases f x A y h with rfl | he | ⟨ss, ds, it, ft, rfl, hc⟩
  · exact fun v hv => hv
  · exact temps_of_erase he
  · rcases hc with ⟨a, d, -, rfl⟩ | ⟨pairs, -, rfl⟩
    · intro v hv; simp [temps] at hv
    · intro v hv; simpa [temps] using hv

theorem elim_length_le (f : XFunction) (x : XInstruction) (A : IndexSet) :
    (eliminateInstruction f x A).length ≤ 1 := by
  cases x
  case parmove ss ds it ft =>
    simp only [eliminateInstruction]
    generalize List.filter _ _ = pairs
    rcases pairs with _ | ⟨⟨a, d⟩, _ | ⟨q, l⟩⟩ <;> simp
  case builtin e args res => cases e <;> simp [eliminateInstruction]
  all_goals simp only [eliminateInstruction]; (try split) <;> simp

theorem eliminateBlock_noPar (f : XFunction) (A : IndexSet) {is : List XInstruction} (h : NoPar is) :
    NoPar (LivenessSound.eliminateBlock f is A) := by
  intro y hy
  obtain ⟨x, hx, A', hy'⟩ := SpillPreserve.mem_eliminateBlock f A is y hy
  exact List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    have := temps_elim f x A' y hy' v hv; rw [h x hx] at this; cases this

theorem hp_eliminate (f : XFunction) (A : IndexSet) {is : List XInstruction} (h : HP is) :
    HP (LivenessSound.eliminateBlock f is A) := by
  obtain ⟨P, R, rfl, hP, hR⟩ := h
  rcases P with _ | ⟨a, _ | ⟨a', P⟩⟩
  · exact hp_of_noPar (eliminateBlock_noPar f A hR)
  · rw [List.singleton_append, SlotShape.eliminateBlock_cons]
    exact hp_head (elim_length_le _ _ _) (eliminateBlock_noPar f A hR)
  · simp at hP

/-- A temporary of a parallel move of `X`. -/
def TmOf (X : XFunction) (v : Nat) : Prop :=
  ∃ (k : Nat) (b : XBlock), X.blocks[k]? = some b ∧ ∃ y ∈ b.instructions, v ∈ temps y

section Orig
variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction}

theorem o_hp (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) :
    ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      HP b.instructions := by
  intro k b hb
  rw [LivenessSound.eliminateDeadCode_blocks] at hb
  cases h0 : initial.blocks[k]? with
  | none => rw [h0] at hb; cases hb
  | some b0 =>
      rw [h0] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      exact hp_eliminate _ _ (buildXTL_hp hinit k b0 h0)

/-- An original parallel move's temporaries are those of a parallel move of the same block of
`buildXTL`'s output. -/
theorem o_temps (L0 : Liveness) :
    ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      ∀ y ∈ b.instructions, ∀ v ∈ temps y,
        ∃ b0, initial.blocks[k]? = some b0 ∧ ∃ y0 ∈ b0.instructions, v ∈ temps y0 :=
  SpillPreserve.eliminateDeadCode_preserves initial L0
    (fun k y => ∀ v ∈ temps y, ∃ b0, initial.blocks[k]? = some b0 ∧ ∃ y0 ∈ b0.instructions, v ∈ temps y0)
    (fun _ b hb x hx _ _ hy v hv => ⟨b, hb, x, hx, temps_elim _ _ _ _ hy v hv⟩)

theorem tm_block (hinit : buildXTL cfg source types = .ok initial) {k k' : Nat} {b b' : XBlock}
    {y y' : XInstruction} {v : Nat} (hb : initial.blocks[k]? = some b) (hy : y ∈ b.instructions)
    (hv : v ∈ temps y) (hb' : initial.blocks[k']? = some b') (hy' : y' ∈ b'.instructions)
    (hv' : v ∈ temps y') : k = k' := by
  obtain ⟨N, lo, hi, hblk, hord⟩ := TempsDead.buildXTL_fresh hinit
  obtain ⟨t1, t2, -⟩ := ((hblk k b hb).2.2 y hy).1 v hv
  obtain ⟨t1', t2', -⟩ := ((hblk k' b' hb').2.2 y' hy').1 v hv'
  have hk : k < initial.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hk' : k' < initial.blocks.size := (Array.getElem?_eq_some_iff.mp hb').1
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hlt
  · have := hord k k' hlt hk'; omega
  · rfl
  · have := hord k' k hlt hk; omega

theorem tm_lt (hinit : buildXTL cfg source types = .ok initial) {v : Nat} (h : TmOf initial v) :
    v < initial.variables.size := by
  obtain ⟨N, lo, hi, hblk, -⟩ := TempsDead.buildXTL_fresh hinit
  obtain ⟨k, b, hb, y, hy, hv⟩ := h
  have := ((hblk k b hb).2.2 y hy).1 v hv
  have := (hblk k b hb).2.1
  obtain ⟨-, h2, -⟩ := ((hblk k b hb).2.2 y hy).1 v hv
  omega

theorem tm_not_machine (hinit : buildXTL cfg source types = .ok initial) {v : Nat}
    (h : TmOf initial v) (m : X86.Machregs.mreg) : v ≠ machineIndex m := by
  obtain ⟨N, lo, hi, hblk, -⟩ := TempsDead.buildXTL_fresh hinit
  obtain ⟨k, b, hb, y, hy, hv⟩ := h
  obtain ⟨-, -, h3⟩ := ((hblk k b hb).2.2 y hy).1 v hv
  intro heq
  rw [heq, ((XTLFixed.buildXTL_binv hinit).2 m).2] at h3
  cases h3

/-- In the original function, parallel-move temporaries occur only as temporaries. -/
theorem o_tq (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) :
    ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      ∀ x ∈ b.instructions, TQ (fun v => ¬ TmOf initial v) (TmOf initial) x := by
  obtain ⟨N, lo, hi, hblk, hord⟩ := TempsDead.buildXTL_fresh hinit
  have h0 : ∀ (k : Nat) (b : XBlock), initial.blocks[k]? = some b → ∀ x ∈ b.instructions,
      TQ (fun v => ¬ TmOf initial v) (TmOf initial) x := by
    intro k b hb x hx
    refine tq_iff.mpr ⟨fun w hw ⟨k', b', hb', y', hy', hv'⟩ => ?_, fun v hv => ⟨k, b, hb, x, hx, hv⟩⟩
    obtain ⟨hN, -, hbf⟩ := hblk k b hb
    obtain ⟨hN', -, hbf'⟩ := hblk k' b' hb'
    obtain ⟨t1, t2, t3⟩ := (hbf' y' hy').1 w hv'
    have hk : k < initial.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    have hk' : k' < initial.blocks.size := (Array.getElem?_eq_some_iff.mp hb').1
    rcases (hbf x hx).2 w hw with (hw | ⟨l, hl⟩) | ⟨w1, w2, hnp⟩
    · omega
    · rw [t3] at hl; cases hl
    · rcases Nat.lt_trichotomy k k' with hlt | rfl | hlt
      · have := hord k k' hlt hk'; omega
      · rw [hb] at hb'; cases hb'
        rw [hnp y' hy'] at hv'; cases hv'
      · have := hord k' k hlt hk; omega
  exact SpillPreserve.eliminateDeadCode_preserves initial L0 (fun _ y => TQ _ _ y)
    (fun k b hb x hx A y hy => TempsDead.tq_eliminate _ x A (h0 k b hb x hx) y hy)

end Orig

/-! ## Spill rounds copy parallel moves -/

/-- Every parallel move of a spill round is one of the same block of the original function. -/
theorem f_parmove {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (h : insertSpills O spilled round = .ok (F, n)) :
    ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions,
      ∀ ss ds it ft, y = .parmove ss ds it ft → ∃ b0, O.blocks[k]? = some b0 ∧ y ∈ b0.instructions :=
  SpillPreserve.insertSpills_preserves
    (fun k y => ∀ ss ds it ft, y = .parmove ss ds it ft → ∃ b0, O.blocks[k]? = some b0 ∧
      y ∈ b0.instructions)
    (fun k b hb y hy _ _ _ _ _ => ⟨b, hb, hy⟩)
    (fun age k b hb x hx => SpillPreserve.spillInstruction_codeP
      (fun _ _ => ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h),
        (fun _ _ _ _ h => by cases h)⟩) _ age x
      fun y he ss ds it ft hy => ⟨b, hb, (erase_parmove he hy) ▸ hx⟩) h

/-! ## Code emitted after a cut keeps a shape predicate -/

/-- Every instruction emitted after the first `n` satisfies `P`. -/
def SegP (n : Nat) (P : XInstruction → Prop) (s : SpillState) : Prop :=
  ∀ y ∈ s.code.toList.drop n, P y

section Seg
open CompCert4Lean.Allocator.Complete.SpillPreserve (Spills retA_saveValue retA_saveBuiltin pres_bind_ret
  pres_forM_mem)
variable (n : Nat) (P : XInstruction → Prop)

theorem segP_modify (f : SpillState → SpillState) (hf : ∀ s, (f s).code = s.code) :
    Pres (SegP n P) (modify f : SpillM Unit) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    Except.pure, Except.ok.injEq] at h
  cases h; unfold SegP; rw [hf]; exact hs

theorem segP_get : Pres (SegP n P) (get : SpillM SpillState) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [get, getThe, MonadStateOf.get, StateT.get, StateT.run, pure, Except.pure,
    Except.ok.injEq] at h
  cases h; exact hs

theorem segP_emitSpill {x : XInstruction} (hx : P x) : Pres (SegP n P) (emitSpill x) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [emitSpill, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run,
    pure, Except.pure, Except.ok.injEq] at h
  cases h
  intro y hy
  simp only [Array.toList_push, List.drop_append, List.mem_append] at hy
  rcases hy with hy | hy
  · exact hs y hy
  · have := List.mem_of_mem_drop hy
    simp only [List.mem_singleton] at this
    subst this; exact hx

theorem segP_killValue (v : Nat) : Pres (SegP n P) (killValue v) := segP_modify n P _ fun _ => rfl
theorem segP_rememberValue (v t : Nat) : Pres (SegP n P) (rememberValue v t) :=
  segP_modify n P _ fun _ => rfl

theorem segP_spillTemporary (v : Nat) : Pres (SegP n P) (spillTemporary v) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [spillTemporary, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, Except.bind, Except.pure] at h
  cases hv : s.variables[v]? with
  | none =>
      rw [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h
  | some info =>
      rw [hv] at h
      simp only [StateT.bind, StateT.pure, set, StateT.set] at h
      obtain ⟨_, rfl⟩ := h
      exact hs

variable {n P}

macro "segP_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply segP_killValue
  | with_reducible apply segP_rememberValue
  | with_reducible apply segP_spillTemporary
  | with_reducible apply segP_get
  | (with_reducible apply segP_modify; intro _; rfl)
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_map
  | with_reducible apply pres_bind
  | split))

theorem segP_reloadValue (hh : Helpers P) (sp : IndexSet) (v : Nat) :
    Pres (SegP n P) (reloadValue sp v) := by
  unfold reloadValue
  repeat (first
    | (intro _)
    | (dsimp only)
    | (apply segP_emitSpill; exact (hh _ _).2.1)
    | with_reducible apply segP_rememberValue
    | with_reducible apply segP_spillTemporary
    | with_reducible apply segP_get
    | (with_reducible apply segP_modify; intro _; rfl)
    | with_reducible apply pres_pure
    | with_reducible apply pres_bind
    | split)

theorem segP_saveValue (sp : IndexSet) (v : Nat) : Pres (SegP n P) (saveValue sp v) := by
  unfold saveValue; segP_tac

theorem segP_reloadBuiltin (hh : Helpers P) (sp : IndexSet) :
    ∀ a, Pres (SegP n P) (reloadBuiltin sp a)
  | .BA x => by
      unfold reloadBuiltin; exact pres_bind (segP_reloadValue hh ..) fun _ => pres_pure _ _
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact pres_bind (segP_reloadBuiltin hh sp h) fun _ =>
        pres_bind (segP_reloadBuiltin hh sp l) fun _ => pres_pure _ _
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact pres_bind (segP_reloadBuiltin hh sp h) fun _ =>
        pres_bind (segP_reloadBuiltin hh sp l) fun _ => pres_pure _ _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact pres_pure _ _

theorem segP_saveBuiltin (sp : IndexSet) : ∀ a, Pres (SegP n P) (saveBuiltin sp a)
  | .BR x => by
      unfold saveBuiltin; exact pres_bind (segP_saveValue ..) fun _ => pres_pure _ _
  | .BR_none => by unfold saveBuiltin; exact pres_pure _ _
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact pres_bind (segP_saveBuiltin sp h) fun _ =>
        pres_bind (segP_saveBuiltin sp l) fun _ => pres_pure _ _

theorem segP_forM_spills (hh : Helpers P) {l : List XInstruction}
    (hl : Spills l) : Pres (SegP n P) (l.forM emitSpill) :=
  pres_forM_mem _ l fun y hy => by
    obtain ⟨u, w, rfl⟩ := hl y hy
    exact segP_emitSpill n P (hh _ _).2.2

theorem segP_save_bind {β : Type} (sp : IndexSet) (v : Nat)
    {k : Nat × List XInstruction → SpillM β}
    (hk : ∀ a b, Spills b → Pres (SegP n P) (k (a, b))) : Pres (SegP n P) (saveValue sp v >>= k) :=
  pres_bind_ret (segP_saveValue sp v) (retA_saveValue sp v) fun ⟨a, b⟩ h => hk a b h

theorem segP_saveBuiltin_bind {β : Type} (sp : IndexSet)
    (r : builtin_res Nat) {k : builtin_res Nat × List XInstruction → SpillM β}
    (hk : ∀ a b, Spills b → Pres (SegP n P) (k (a, b))) : Pres (SegP n P) (saveBuiltin sp r >>= k) :=
  pres_bind_ret (segP_saveBuiltin sp r) (retA_saveBuiltin sp r) fun ⟨a, b⟩ h => hk a b h

/-- **`spillInstruction` emits, after any cut, helpers and instructions shaped like its input.** -/
theorem spillInstruction_segP (hh : Helpers P) (sp : IndexSet)
    (age : Nat) (x : XInstruction) (hx : ∀ y, erase y = erase x → P y) :
    Pres (SegP n P) (spillInstruction sp age x) := by
  unfold spillInstruction
  refine pres_bind (segP_modify n P _ fun _ => rfl) fun _ => ?_
  split
  all_goals repeat (first
    | (intro _)
    | (dsimp only)
    | (with_reducible apply segP_save_bind; intro _ _ _)
    | (with_reducible apply segP_saveBuiltin_bind; intro _ _ _)
    | (apply segP_forM_spills hh; assumption)
    | (apply segP_emitSpill; first
        | exact (hh _ _).1 | exact (hh _ _).2.1 | exact (hh _ _).2.2 | exact hx _ rfl)
    | with_reducible apply segP_killValue
    | with_reducible apply segP_rememberValue
    | with_reducible apply segP_spillTemporary
    | (with_reducible apply pres_forM_mem; intro _ _)
    | (with_reducible apply pres_mapM; intro _)
    | exact segP_reloadValue hh sp _
    | exact segP_reloadBuiltin hh sp _
    | (with_reducible apply segP_modify; intro _; rfl)
    | with_reducible apply pres_throw
    | with_reducible apply pres_pure
    | with_reducible apply pres_map
    | with_reducible apply pres_bind
    | split)

/-- Instructions without temporaries expand to instructions without temporaries. -/
theorem spillInstruction_noTemps (sp : IndexSet) (age : Nat) (x : XInstruction) (hx : temps x = []) :
    Pres (SegP n fun y => temps y = []) (spillInstruction sp age x) :=
  spillInstruction_segP (fun _ _ => ⟨rfl, rfl, rfl⟩) sp age x fun _ he => temps_nil_of_erase he hx

end Seg

/-! ## Reloads and spills of a spill round use fresh temporaries -/

/-- A reload's destination and a spill's source are at least `N`. -/
def RF (N : Nat) : XInstruction → Prop
  | .reload _ t => N ≤ t
  | .spill t _ => N ≤ t
  | _ => True

/-- The result of an operation, which a two-address expansion may remember as a temporary. -/
def resOf : XInstruction → List Nat
  | .op _ _ r => [r]
  | _ => []

section RFproof
open IncomingProof

variable {G : Nat → Prop} {N : Nat} {Q : XInstruction → Prop}

theorem pr_spillTemporary_fresh (hG : ∀ v, N ≤ v → G v) (v : Nat) :
    PR G N Q (spillTemporary v) (fun t => N ≤ t ∧ G t) := by
  intro s hs a s' h
  simp only [spillTemporary, StateT.run, bind, StateT.bind, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, Pure.pure, Except.bind, Except.pure] at h
  cases hv : s.variables[v]? with
  | none =>
      rw [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h
  | some info =>
      rw [hv] at h
      simp only [StateT.bind, StateT.pure, set, StateT.set] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨by have := hs.1; simp; omega, hs.2.1, hs.2.2⟩, hs.1, hG _ hs.1⟩

theorem pr_reloadValue_fresh (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) (v : Nat)
    (hq : ∀ t, N ≤ t → Q (.reload v t)) : PR G N Q (reloadValue sp v) (fun _ => True) := by
  unfold reloadValue
  split
  · exact PR.pure trivial
  · refine PR.get.bind fun st _ => ?_
    split
    · exact PR.seq (PR.modify _ fun s hs => ⟨hs.1, hs.2.1, hs.2.2⟩) (PR.pure trivial)
    · exact (pr_spillTemporary_fresh hG v).bind fun t ht =>
        PR.seq (pr_emitSpill (hq t ht.1)) (PR.seq (pr_rememberValue ht.2) (PR.pure trivial))

theorem pr_reloads_fresh (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) :
    ∀ (l : List Nat), (∀ v ∈ l, ∀ t, N ≤ t → Q (.reload v t)) →
      PR G N Q (l.mapM (reloadValue sp)) (fun _ => True)
  | [], _ => by rw [List.mapM_nil]; exact PR.pure trivial
  | v :: l, hq => by
      rw [List.mapM_cons]
      exact (pr_reloadValue_fresh hG sp v (hq v List.mem_cons_self)).bind fun _ _ =>
        (pr_reloads_fresh hG sp l fun w hw => hq w (List.mem_cons_of_mem _ hw)).bind fun _ _ =>
          PR.pure trivial

theorem pr_saveValue_fresh (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) (v : Nat) :
    PR G N Q (saveValue sp v) (fun p => ∀ y ∈ p.2, ∃ t, N ≤ t ∧ y = .spill t v) := by
  unfold saveValue
  refine PR.seq (pr_killValue v) ?_
  split
  · exact PR.pure fun y hy => by cases hy
  · exact (pr_spillTemporary_fresh hG v).bind fun t ht => PR.seq (pr_rememberValue ht.2)
      (PR.pure fun y hy => by simp at hy; exact ⟨t, ht.1, hy⟩)

/-- **`spillInstruction` reloads into and spills from fresh temporaries.** Its remembered
temporaries are fresh or the result of the instruction, for a two-address operation. -/
theorem pr_spill_rf (N : Nat) (sp : IndexSet) (age : Nat) (x : XInstruction) :
    PR (fun v => N ≤ v ∨ v ∈ resOf x) N (RF N) (spillInstruction sp age x) (fun _ => True) := by
  have hG : ∀ v, N ≤ v → N ≤ v ∨ v ∈ resOf x := fun v h => .inl h
  unfold spillInstruction
  refine PR.seq (pr_trim 3 age) ?_
  cases x with
  | move a d =>
      have hGn : ∀ v, N ≤ v ∨ v ∈ resOf (.move a d) → N ≤ v := fun v h =>
        h.resolve_right (by simp [resOf])
      dsimp only
      split
      · exact PR.seq pr_clear (PR.seq (pr_emitSpill trivial) pr_clear)
      split
      · rename_i hc
        have ha : sp.contains a = true := by simp_all
        exact (pr_reloadValue hG sp a (fun t ht => hGn t ht)).bind fun t ht =>
          PR.seq (pr_emitSpill (hGn t (ht.2 ha))) (PR.seq (pr_killValue d) (pr_rememberValue (ht.2 ha)))
      · exact PR.seq (pr_emitSpill trivial) (pr_killValue d)
  | reload _ _ => exact PR.throw _ _
  | spill _ _ => exact PR.throw _ _
  | parmove ss ds it ft => exact PR.seq (pr_emitSpill trivial) (pr_forM_kill ds)
  | op o args r =>
      have hr : N ≤ r ∨ r ∈ resOf (.op o args r) := .inr (by simp [resOf])
      dsimp only
      split
      · rename_i first rest _
        have hq : ∀ v ∈ rest, ∀ t, N ≤ t → RF N (.reload v t) := fun _ _ _ h => h
        split
        · exact (pr_reloads_fresh hG sp rest hq).bind fun _ _ =>
            PR.seq (pr_emitSpill trivial) (pr_killValue r)
        · exact (pr_spillTemporary_fresh hG r).bind fun t ht => (pr_reloads_fresh hG sp rest hq).bind
            fun _ _ => PR.seq (pr_emitSpill trivial) (PR.seq (pr_emitSpill trivial)
              (PR.seq (pr_emitSpill ht.1) (PR.seq (pr_killValue r) (pr_rememberValue ht.2))))
        · exact PR.seq (pr_killValue r) (PR.seq (pr_rememberValue hr) (PR.seq (pr_emitSpill trivial)
            ((pr_reloads_fresh hG sp rest hq).bind fun _ _ =>
              PR.seq (pr_emitSpill trivial) (pr_killValue r))))
        · exact (pr_spillTemporary_fresh hG r).bind fun t ht => PR.seq (pr_rememberValue ht.2)
            (PR.seq (pr_emitSpill ht.1) ((pr_reloads_fresh hG sp rest hq).bind fun _ _ =>
              PR.seq (pr_emitSpill trivial) (PR.seq (pr_emitSpill ht.1)
                (PR.seq (pr_killValue r) (PR.seq (pr_killValue t) (pr_rememberValue ht.2))))))
      · exact (pr_reloads_fresh hG sp _ fun _ _ _ h => h).bind fun _ _ =>
          (pr_saveValue_fresh hG sp r).bind fun p hp => by
            obtain ⟨r', after⟩ := p
            exact PR.seq (pr_emitSpill trivial) (pr_forM_emit _ fun y hy => by
              obtain ⟨t, ht, rfl⟩ := hp y hy; exact ht)
  | load c a args d =>
      have hGn : ∀ v, N ≤ v ∨ v ∈ resOf (.load c a args d) → N ≤ v := fun v h =>
        h.resolve_right (by simp [resOf])
      exact (pr_reloads hG sp _ fun _ _ t ht => hGn t ht).bind fun _ _ =>
        (pr_saveValue hG sp d).bind fun p hp => by
          obtain ⟨d', after⟩ := p
          exact PR.seq (pr_emitSpill trivial) (pr_forM_emit _ fun y hy => by
            obtain ⟨t, ht, rfl⟩ := hp.2 y hy; exact hGn t ht)
  | store c a args src =>
      have hGn : ∀ v, N ≤ v ∨ v ∈ resOf (.store c a args src) → N ≤ v := fun v h =>
        h.resolve_right (by simp [resOf])
      exact (pr_reloads hG sp _ fun _ _ t ht => hGn t ht).bind fun _ _ =>
        (pr_reloadValue hG sp src (fun t ht => hGn t ht)).bind fun _ _ => pr_emitSpill trivial
  | call sg tgt args res =>
      have hGn : ∀ v, N ≤ v ∨ v ∈ resOf (.call sg tgt args res) → N ≤ v := fun v h =>
        h.resolve_right (by simp [resOf])
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        exact (PR.map Sum.inl (pr_reloadValue hG sp v (fun t ht => hGn t ht))).bind fun _ _ =>
          PR.seq (pr_emitSpill trivial) pr_clear
      · exact (PR.pure (R := fun _ => True) trivial).bind fun _ _ =>
          PR.seq (pr_emitSpill trivial) pr_clear
  | tailcall sg tgt args =>
      have hGn : ∀ v, N ≤ v ∨ v ∈ resOf (.tailcall sg tgt args) → N ≤ v := fun v h =>
        h.resolve_right (by simp [resOf])
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        exact (PR.map Sum.inl (pr_reloadValue hG sp v (fun t ht => hGn t ht))).bind fun _ _ =>
          PR.seq (pr_emitSpill trivial) pr_clear
      · exact (PR.pure (R := fun _ => True) trivial).bind fun _ _ =>
          PR.seq (pr_emitSpill trivial) pr_clear
  | builtin e args res =>
      have hGn : ∀ v, N ≤ v ∨ v ∈ resOf (.builtin e args res) → N ≤ v := fun v h =>
        h.resolve_right (by simp [resOf])
      have hsave : ∀ (args' : List (builtin_arg Nat)) (k : SpillM Unit),
          PR (fun v => N ≤ v ∨ v ∈ resOf (.builtin e args res)) N (RF N) k (fun _ => True) →
          PR (fun v => N ≤ v ∨ v ∈ resOf (.builtin e args res)) N (RF N)
            (saveBuiltin sp res >>= fun p =>
              emitSpill (.builtin e args' p.1) >>= fun _ =>
                p.2.forM emitSpill >>= fun _ => k) (fun _ => True) := by
        intro args' k hk
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        exact PR.seq (pr_emitSpill trivial) (PR.seq (pr_forM_emit _ fun y hy => by
          obtain ⟨t, u, ht, -, rfl⟩ := hp.2 y hy; exact hGn t ht) hk)
      have hsave2 : ∀ (args' : List (builtin_arg Nat)),
          PR (fun v => N ≤ v ∨ v ∈ resOf (.builtin e args res)) N (RF N)
            (saveBuiltin sp res >>= fun p =>
              emitSpill (.builtin e args' p.1) >>= fun _ => p.2.forM emitSpill) (fun _ => True) := by
        intro args'
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        exact PR.seq (pr_emitSpill trivial) (pr_forM_emit _ fun y hy => by
          obtain ⟨t, u, ht, -, rfl⟩ := hp.2 y hy; exact hGn t ht)
      have hrb := pr_reloadBuiltins (Q := RF N) hG sp args (fun _ _ t ht => hGn t ht)
      cases e
      all_goals dsimp only
      all_goals first
        | exact hsave2 args
        | exact hsave args _ (PR.pure trivial)
        | exact hrb.bind fun a' _ => hsave a' _ (PR.pure trivial)
        | exact hrb.bind fun a' _ => hsave a' _ pr_clear
        | exact PR.seq pr_clear (hrb.bind fun a' _ => hsave a' _ pr_clear)
        | exact PR.seq (pr_forM_kill _) (hsave2 args)
  | branch _ => exact pr_emitSpill trivial
  | cond c args a b =>
      have hGn : ∀ v, N ≤ v ∨ v ∈ resOf (.cond c args a b) → N ≤ v := fun v h =>
        h.resolve_right (by simp [resOf])
      exact (pr_reloads hG sp _ fun _ _ t ht => hGn t ht).bind fun _ _ => pr_emitSpill trivial
  | jumptable v tbl =>
      have hGn : ∀ w, N ≤ w ∨ w ∈ resOf (.jumptable v tbl) → N ≤ w := fun w h =>
        h.resolve_right (by simp [resOf])
      exact (pr_reloadValue hG sp v (fun t ht => hGn t ht)).bind fun _ _ => pr_emitSpill trivial
  | ret args => exact PR.seq (pr_emitSpill trivial) pr_clear

end RFproof

theorem rf_run (sp : IndexSet) (age N : Nat) (b : Bool) :
    ∀ (L : List XInstruction) (s s' : SpillState), N ≤ s.variables.size →
      (∀ e ∈ s.equations, N ≤ e.temporary) → CodeP (RF N) s →
      (L.forM (spillStep sp age b)).run s = .ok ((), s') →
      N ≤ s'.variables.size ∧ (∀ e ∈ s'.equations, N ≤ e.temporary) ∧ CodeP (RF N) s'
  | [], s, s', h1, h2, h3, h => by
      have h' : (pure () : SpillM Unit).run s = .ok ((), s') := h
      simp only [Pure.pure] at h'
      obtain ⟨-, rfl⟩ := h'
      exact ⟨h1, h2, h3⟩
  | x :: L, s, s', h1, h2, h3, h => by
      obtain ⟨s1, hx, hL⟩ := SpillWindows.run_forM_cons h
      obtain ⟨t1, hx1, rfl⟩ := SpillStep.spillStep_run hx
      have h1' : N ≤ (SpillStep.clearIf b s).variables.size := by simpa using h1
      have h2' : ∀ e ∈ (SpillStep.clearIf b s).equations, N ≤ e.temporary := fun e he =>
        h2 e (SpillStep.mem_clearIf he)
      have h3' : CodeP (RF N) (SpillStep.clearIf b s) := fun y hy => h3 y (by simpa using hy)
      have hk := pr_spill_rf N sp age x _ ⟨h1', fun e he => .inl (h2' e he), h3'⟩ () t1 hx1
      have ht := SpillLiveness.spillInstruction_track (V := N)
        (C := (SpillStep.clearIf b s).code.toList) sp age x _
        (SpillLiveness.Track.start ⟨h1', fun e he => .inl (h2' e he)⟩)
      rw [hx1] at ht
      exact rf_run sp age N b L _ s' (by simpa using hk.1.1)
        (fun e he => (ht.1.2 e (SpillStep.mem_clearIf he)).elim id False.elim)
        (fun y hy => hk.1.2.2 y (by simpa using hy)) hL

/-- **Spill rounds reload into and spill from fresh temporaries.** -/
theorem insertSpills_rf {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (hpred : LivenessSound.PredWF O) (h : insertSpills O spilled round = .ok (F, n)) :
    ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions, RF O.variables.size y := by
  obtain ⟨rec, hsz, hall⟩ := SpillIncoming.insertSpills_incomingP
    (fun E => ∀ e ∈ E, O.variables.size ≤ e.temporary) (fun _ he => by simp at he)
    (fun _ _ _ s0 s1 hs0 hc hP hr =>
      (rf_run _ _ _ _ _ s0 s1 hs0 hP (fun y hy => by simp [hc] at hy) hr).2.1) hpred h
  intro k b hb y hy
  have hk : k < O.blocks.size := by rw [← hsz]; exact (Array.getElem?_eq_some_iff.1 hb).1
  obtain ⟨⟨b0, b', -, hb', hc, hrun, hcode, hv1, -⟩, -, hP⟩ := hall k hk
  rw [hb] at hb'; cases hb'
  exact (rf_run _ _ _ _ _ _ _ hv1 hP (fun y hy => by simp [hc] at hy) hrun).2.2 y (hcode ▸ hy)

/-! ## I5 and I4 -/

section Main
variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction}

theorem predWF_O (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) :
    LivenessSound.PredWF (eliminateDeadCode initial L0).1 := by
  have hwt := RTLtyping.type_function_correct cfg source types htypes
  exact LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _)
    (Outcome.of_ok (buildXTL_spec cfg source types hwt) hinit).2.2.1

/-- **I5.** An unspillable variable of a spill round is fresh or an original parallel move's
scratch. -/
theorem unsp_origin (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) {spilled : IndexSet}
    {round n : Nat} {F : XFunction}
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (L : Liveness) :
    ∀ u, Provenance.Unsp (buildInterference cfg F L) u →
      (eliminateDeadCode initial L0).1.variables.size ≤ u ∨ Scratch (eliminateDeadCode initial L0).1 u := by
  intro u hu
  obtain ⟨b, hb, y, hy, hu'⟩ := UnspillableOrigin.buildInterference_unsp_origin cfg F L u hu
  obtain ⟨k, hk⟩ : ∃ k, F.blocks[k]? = some b := by
    rw [Array.mem_toList_iff] at hb
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hb
    exact ⟨k, Array.getElem?_eq_getElem hk⟩
  have hrf := insertSpills_rf (predWF_O htypes hinit L0) hround k b hk y hy
  cases y with
  | reload v t =>
      simp only [Provenance.registerTemps, List.mem_singleton] at hu'
      subst hu'; exact .inl hrf
  | spill t d =>
      simp only [Provenance.registerTemps, List.mem_singleton] at hu'
      subst hu'; exact .inl hrf
  | parmove ss ds it ft =>
      obtain ⟨b0, hb0, hy0⟩ := f_parmove hround k b hk _ hy ss ds it ft rfl
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hy0
      exact .inr ⟨k, b0, pre, ss, ds, it, ft, post, hb0, hsplit, by
        simpa [Provenance.registerTemps] using hu'⟩
  | _ => simp [Provenance.registerTemps] at hu'

/-- No instruction of a spill round names a parallel-move temporary outside a parallel move's
temporaries. -/
theorem f_others (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness)
    (hpred : LivenessSound.PredWF (eliminateDeadCode initial L0).1) {spilled : IndexSet}
    {round n : Nat} {F : XFunction}
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n)) {u : Nat}
    (hu : TmOf initial u) :
    ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions, u ∉ others y := by
  have hlt := tm_lt hinit hu
  have hsz : (eliminateDeadCode initial L0).1.variables.size = initial.variables.size := rfl
  have := TempsDead.insertSpills_tq (fun v => v ≠ u) (fun _ => True)
    (fun v hv heq => by subst heq; omega) hpred
    (fun k b hb x hx => tq_iff.mpr ⟨fun v hv heq => (tq_iff.mp (o_tq hinit L0 k b hb x hx)).1 v hv
      (heq ▸ hu), fun _ _ => trivial⟩) hround
  intro k b hb y hy hmem
  exact (tq_iff.mp (this k b hb y hy)).1 u hmem rfl

/-- **I4.** A parallel move's scratch is local to the window of its expansion. -/
theorem scratch_local (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness)
    (hpred : LivenessSound.PredWF (eliminateDeadCode initial L0).1) {spilled : IndexSet}
    {round n : Nat} {F : XFunction} {L : Liveness}
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L) {maxAge : Nat} {rec : Nat → SpillState × SpillState}
    (hrec : SpillExpansion.Rec (eliminateDeadCode initial L0).1 F spilled maxAge rec) {j : Nat}
    {pre : List XInstruction} {ss ds : List Nat} {it ft : Nat}
    {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState}
    (hx : SpillWindows.Expansion (eliminateDeadCode initial L0).1 F spilled maxAge j pre
      (.parmove ss ds it ft) rest Fpre seg Fpost s s')
    (hpre : (pre.forM (spillStep spilled maxAge
      (SpillStep.blockTouches (eliminateDeadCode initial L0).1 j))).run (rec j).1 = .ok ((), s))
    {u : Nat} (hu : u = it ∨ u = ft) : LocalCompetitors.Local F L u j Fpre seg Fpost := by
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  have hJt : u ∈ temps (.parmove ss ds it ft) := by rcases hu with rfl | rfl <;> simp [temps]
  obtain ⟨c0, hc0, y0, hy0, hv0⟩ := o_temps L0 j b0 hb0 _ (by rw [hsplit]; simp) u hJt
  have hTm : TmOf initial u := ⟨j, c0, hc0, y0, hy0, hv0⟩
  obtain ⟨rfl, hrestnp⟩ := hp_split (o_hp hinit L0 j b0 hb0) hsplit (by simp [temps])
  have hothers := f_others hinit L0 hpred hround hTm
  have hused : ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions,
      u ∉ instructionUses y := fun k b hb y hy huse =>
    hothers k b hb y hy (TempsDead.uses_others y u huse)
  obtain ⟨b, hb, hbi⟩ := hx.block
  have hs : s = (rec j).1 := by
    have h' : (pure () : SpillM Unit).run (rec j).1 = .ok ((), s) := hpre
    simp only [Pure.pure] at h'
    obtain ⟨-, rfl⟩ := h'
    rfl
  obtain ⟨⟨-, -, -, -, hc, -⟩, -⟩ := hrec j b hb
  have hFpre : Fpre = [] := by rw [← hx.code.1, hs, hc]
  obtain ⟨s1, hrun1, hcode1⟩ := hx.post
  have hnp : ∀ y ∈ Fpost, temps y = [] := by
    have hP := SpillPreserve.pres_forM_mem
      (I := SegP s'.code.toList.length (fun y => temps y = [])) _ rest
      (fun x hx => XTLFixed.pres_spillStep (b := SpillStep.blockTouches (eliminateDeadCode initial L0).1 j)
        (fun _ h => h) (spillInstruction_noTemps spilled maxAge x (hrestnp x hx)))
    rw [pres_unfold] at hP
    have := hP s' (by intro y hy; rw [List.drop_length] at hy; cases hy) _ _ hrun1
    intro y hy
    apply this
    rw [hcode1, ← hx.code.2, List.drop_left]
    exact hy
  have hmemb : ∀ y ∈ seg ++ Fpost, y ∈ b.instructions := fun y hy => by
    rw [hbi, hFpre]; simpa using hy
  have hdead : ∀ c : List XInstruction, (∀ y ∈ c, y ∈ b.instructions) →
      u ∉ c.foldr (liveBefore F) (L.after[j]?.getD {}) := by
    intro c hcb hl
    rcases TempsDead.foldr_uses F c _ u hl with ⟨y, hy, huse⟩ | ha
    · exact hused j b hb y (hcb y hy) huse
    · obtain ⟨_, _, _, _, hB⟩ := ((LiveLeast.analyzeLiveness_live hL) j u).2 ha
      obtain ⟨k, b', hb', y, hy, huse⟩ := TempsDead.liveB_used hB
      exact hused k b' hb' y hy huse
  refine ⟨⟨b, hb, hbi⟩, ?_, ?_, hdead _ fun y hy => hmemb y (List.mem_append_right _ hy),
    hdead _ hmemb, tm_not_machine hinit hTm⟩
  · intro i bi hbi' ins hins hmem
    rcases TempsDead.vars_split ins u hmem with ho | ht
    · exact absurd ho (hothers i bi hbi' ins hins)
    · cases ins
      case parmove ss' ds' it' ft' =>
        obtain ⟨c, hc, hinsc⟩ := f_parmove hround i bi hbi' _ hins _ _ _ _ rfl
        obtain ⟨c0', hc0', y0', hy0', hv0'⟩ := o_temps L0 i c hc _ hinsc u ht
        exact tm_block hinit hc0' hy0' hv0' hc0 hy0 hv0
      all_goals simp [temps] at ht
  · intro ins hins hmem
    rw [hFpre, List.nil_append] at hins
    have hinsb : ins ∈ b.instructions := by rw [hbi, hFpre]; simp [hins]
    rcases TempsDead.vars_split ins u hmem with ho | ht
    · exact hothers j b hb ins hinsb ho
    · rw [hnp ins hins] at ht; cases ht

end Main

end CompCert4Lean.Allocator.Complete.MemberOrigin
