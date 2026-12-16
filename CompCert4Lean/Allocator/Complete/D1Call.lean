import CompCert4Lean.Allocator.Complete.D1Simple
import CompCert4Lean.Allocator.Complete.CallSitesProof

/-!
# D1 for calls and tail calls

A call or tail call clears the equations before reloading its target, so the only variable its
window creates is a fresh target temporary `t` (`call_run`, `tailcall_run`), and nothing older is
visible. `t`'s neighbours are `AX`, the arguments and, for a call, what is live across it and not
its result (`call_neighbours`, `tailcall_neighbours`). Arguments are fixed to the calling
convention's argument registers or slots; register-fixed variables live after the call are its
results (`fixed_live_core`); unspillable unfixed variables live after it would be fresh
temporaries of the (empty) final equations or never-read scratches. So the competitors are among
`AX` and the argument registers of `t`'s class (at most eight, `callW`), plus for a tail call the
unreserved remaining integer registers, which leave `R10` and `R11` free (`tailW`).
-/

namespace CompCert4Lean.Allocator.Complete.D1Call

open CompCert4Lean.Allocator.Complete D1Kinds D1Simple SegShapes LocalCompetitors InterferenceFootprint
open InterferenceSound LivenessSound XTLFixed
open Common.AST Backend Backend.Locations X86.Machregs

theorem run_inl {sp : IndexSet} {v : Nat} {t : Sum Nat Common.AST.ident} {s s' : SpillState}
    (h : (Sum.inl <$> reloadValue sp v : SpillM (Sum Nat Common.AST.ident)).run s = .ok (t, s')) :
    ∃ v', t = .inl v' ∧ RL1 sp s v v' s' := by
  simp only [StateT.run, Functor.map, StateT.map, bind, Except.bind] at h
  cases h1 : reloadValue sp v s with
  | error e => rw [h1] at h; cases h
  | ok r =>
      rw [h1] at h
      obtain ⟨a, s1⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, rfl, reloadValue_rl1 sp h1⟩

/-- A fresh target reload with no equation in scope. -/
theorem inl_run {sp : IndexSet} {v : Nat} {t : Sum Nat Common.AST.ident} {s s' : SpillState}
    (he : s.equations = [])
    (h : (Sum.inl <$> reloadValue sp v : SpillM (Sum Nat Common.AST.ident)).run s = .ok (t, s')) :
    (t = .inl v ∧ s' = s) ∨ ∃ info, t = .inl s.variables.size ∧
      s.variables[v]? = some info ∧
      s' = { s with variables := s.variables.push { type := info.type }
                    code := s.code.push (.reload v s.variables.size)
                    equations := { value := v, temporary := s.variables.size } :: s.equations } := by
  obtain ⟨v', ht, h'⟩ := run_inl h
  clear h
  subst ht
  rcases h' with ⟨-, rfl, rfl⟩ | ⟨-, ⟨e, he', -⟩, -⟩ | ⟨-, info, hi, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · rw [he] at he'; cases he'
  · exact .inr ⟨info, rfl, hi, rfl⟩

theorem call_run {sp : IndexSet} {age : Nat} {sg tgt args res} {s s' : SpillState}
    (h : (spillInstruction sp age (.call sg tgt args res)).run s = .ok ((), s')) :
    s'.equations = [] ∧ (s'.variables.size = s.variables.size ∨
      ∃ v, tgt = .inl v ∧ s'.variables.size = s.variables.size + 1 ∧
        s'.code.toList = s.code.toList ++
          [.reload v s.variables.size, .call sg (.inl s.variables.size) args res]) := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  have e1 := run_modify' h1
  simp only at h
  obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h
  have e2 := run_modify' h2
  subst e1 e2
  cases tgt with
  | inr sym =>
      obtain ⟨t, s3, h3, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h3
      obtain ⟨_, s4, h4, h⟩ := SpillWindows.run_bind h
      have e4 := run_modify' h4
      have e5 := run_modify' h
      subst e4 e5
      exact ⟨rfl, .inl (by simp)⟩
  | inl v =>
      obtain ⟨t, s3, h3, h⟩ := SpillWindows.run_bind h
      obtain ⟨_, s4, h4, h⟩ := SpillWindows.run_bind h
      have e4 := run_modify' h4
      have e5 := run_modify' h
      subst e4 e5
      refine ⟨rfl, ?_⟩
      rcases inl_run rfl h3 with ⟨rfl, rfl⟩ | ⟨info, rfl, hi, rfl⟩
      · exact .inl (by simp)
      · exact .inr ⟨v, rfl, by simp, by simp⟩

theorem tailcall_run {sp : IndexSet} {age : Nat} {sg tgt args} {s s' : SpillState}
    (h : (spillInstruction sp age (.tailcall sg tgt args)).run s = .ok ((), s')) :
    s'.equations = [] ∧ (s'.variables.size = s.variables.size ∨
      ∃ v, tgt = .inl v ∧ s'.variables.size = s.variables.size + 1 ∧
        s'.code.toList = s.code.toList ++
          [.reload v s.variables.size, .tailcall sg (.inl s.variables.size) args]) := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  have e1 := run_modify' h1
  simp only at h
  obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h
  have e2 := run_modify' h2
  subst e1 e2
  cases tgt with
  | inr sym =>
      obtain ⟨t, s3, h3, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h3
      obtain ⟨_, s4, h4, h⟩ := SpillWindows.run_bind h
      have e4 := run_modify' h4
      have e5 := run_modify' h
      subst e4 e5
      exact ⟨rfl, .inl (by simp)⟩
  | inl v =>
      obtain ⟨t, s3, h3, h⟩ := SpillWindows.run_bind h
      obtain ⟨_, s4, h4, h⟩ := SpillWindows.run_bind h
      have e4 := run_modify' h4
      have e5 := run_modify' h
      subst e4 e5
      refine ⟨rfl, ?_⟩
      rcases inl_run rfl h3 with ⟨rfl, rfl⟩ | ⟨info, rfl, hi, rfl⟩
      · exact .inl (by simp)
      · exact .inr ⟨v, rfl, by simp, by simp⟩

/-! ## Neighbours of the target temporary -/

/-- The two-instruction segment `[x, y]` as `a ++ ins :: c`. -/
theorem seg2 {x y ins : XInstruction} {a c : List XInstruction} (h : [x, y] = a ++ ins :: c) :
    (a = [] ∧ ins = x ∧ c = [y]) ∨ (a = [x] ∧ ins = y ∧ c = []) := by
  rcases a with _ | ⟨x', _ | ⟨y', a⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact .inr ⟨by rw [h.1], h.2.1.symm, h.2.2.symm⟩
  · simp at h

section
variable {cfg : Config.CompilerConfig} {F : XFunction} {L : Liveness} {u j : Nat}
  {Fpre Fpost : List XInstruction}

/-- **Call.** A neighbour of the target temporary is `AX`, an argument, or live across the
call and not its result. -/
theorem call_neighbours (hr : analyzeLiveness F = .ok L) (hpost : PostFixpoint F L)
    {v : Nat} {sg : signature} {args res : List Nat}
    (hl : Local F L u j Fpre [.reload v u, .call sg (.inl u) args res] Fpost)
    (hirr : ¬ Adj (buildInterference cfg F L) u u) {w : Nat}
    (hadj : Adj (buildInterference cfg F L) u w) :
    w = machineIndex .AX ∨ w ∈ args ∨
      (w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) ∧ w ∉ res) := by
  have hne : w ≠ u := by rintro rfl; exact hirr hadj
  have hm := hl.not_machine
  obtain ⟨a, ins, c, hseg, hf⟩ := local_foot cfg hr hpost hl hadj
  rcases seg2 hseg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [List.singleton_append, List.foldr_cons] at hf
    rcases hf with hf | hf <;>
      simp only [Foot, liveBefore, mem_erase', mem_addUses, mem_setRemove, targetUses,
        List.mem_append, List.mem_singleton] at hf
    · rcases hf with ⟨-, -, hw⟩ | ⟨-, hu, -⟩
      · rcases hw with ⟨h1, h2⟩ | h1 | h1
        · exact .inr (.inr ⟨h1, h2⟩)
        · exact .inr (.inl h1)
        · exact absurd h1 hne
      · exact absurd hu (hm _)
    · rcases hf with ⟨hw, -⟩ | ⟨-, hw, -⟩
      · exact absurd hw hne
      · exact .inl hw
  · simp only [List.nil_append] at hf
    rcases hf with hf | hf <;>
      simp only [Foot, mem_setRemove, mem_setOfList, targetUses, List.mem_singleton] at hf
    · rcases hf with ⟨m, -, hu, -⟩ | ⟨hu, -⟩
      · exact absurd hu (hm _)
      · exact absurd hu (hm _)
    · rcases hf with ⟨m, -, -, hu, -⟩ | ⟨hw, -⟩
      · exact absurd hu hl.dead_end
      · exact .inl hw

/-- **Tail call.** A neighbour of the target temporary is `AX`, a remaining integer register, or
an argument. -/
theorem tailcall_neighbours (hr : analyzeLiveness F = .ok L) (hpost : PostFixpoint F L)
    {v : Nat} {sg : signature} {args : List Nat}
    (hl : Local F L u j Fpre [.reload v u, .tailcall sg (.inl u) args] Fpost)
    (hirr : ¬ Adj (buildInterference cfg F L) u u) {w : Nat}
    (hadj : Adj (buildInterference cfg F L) u w) :
    (∃ m ∈ (.AX :: integerRemaining : List mreg), w = machineIndex m) ∨ w ∈ args := by
  have hne : w ≠ u := by rintro rfl; exact hirr hadj
  have hm := hl.not_machine
  obtain ⟨a, ins, c, hseg, hf⟩ := local_foot cfg hr hpost hl hadj
  rcases seg2 hseg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [List.singleton_append, List.foldr_cons] at hf
    rcases hf with hf | hf <;>
      simp only [Foot, liveBefore, mem_erase', mem_setOfList, targetUses,
        List.mem_append, List.mem_singleton] at hf
    · rcases hf with ⟨-, -, hw⟩ | ⟨-, hu, -⟩
      · rcases hw with h1 | h1
        · exact .inr h1
        · exact absurd h1 hne
      · exact absurd hu (hm _)
    · rcases hf with ⟨hw, -⟩ | ⟨-, hw, -⟩
      · exact absurd hw hne
      · exact .inl ⟨_, List.mem_cons_self, hw⟩
  · simp only [List.nil_append] at hf
    rcases hf with hf | hf <;> simp only [Foot] at hf
    · obtain ⟨m, -, hu, -⟩ := hf
      exact absurd hu (hm _)
    · obtain ⟨m, hm', hw, -⟩ := hf
      exact .inl ⟨m, hm', hw⟩

end

/-! ## Registers -/

/-- The argument registers of both x86-64 conventions. -/
def paramRegs : List mreg :=
  [.DI, .SI, .DX, .CX, .R8, .R9, .X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7]

theorem loc_arguments_regs (cfg : Config.CompilerConfig) (sg : signature) :
    ∀ p ∈ X86.Conventions1.loc_arguments cfg sg, ∀ r, p = .One (.R r) → r ∈ paramRegs := by
  intro p hp r hr
  unfold X86.Conventions1.loc_arguments at hp
  simp only [CompCert4Lean.X86_64.Archi.ptr64, ite_true] at hp
  split at hp
  · obtain ⟨l, rfl, hl⟩ := ConventionsFacts.win64_above _ _ _ p hp
    cases hr
    rcases hl with ⟨k, -, hk⟩ | ⟨k, -, hk⟩ <;> have hm := List.mem_of_getElem? hk <;>
      cases r <;> simp_all [X86.Conventions1.int_param_regs_win64,
        X86.Conventions1.float_param_regs_win64, paramRegs]
  · obtain ⟨l, rfl, hl⟩ := ConventionsFacts.elf64_above _ _ _ _ p hp
    cases hr
    rcases hl with ⟨k, -, hk⟩ | ⟨k, -, hk⟩ <;> have hm := List.mem_of_getElem? hk <;>
      cases r <;> simp_all [X86.Conventions1.int_param_regs_elf64,
        X86.Conventions1.float_param_regs_elf64, paramRegs]

theorem fixedList_mem {V : Array Variable} :
    ∀ {Ls : List (rpair loc)} {xs : List Nat}, SlotBuild.FixedList V Ls xs → ∀ x ∈ xs,
      ∃ p ∈ Ls, ∃ l, p = .One l ∧ fixedAt V x = some l
  | _, _, .nil, _, hx => absurd hx List.not_mem_nil
  | _, _, .cons ⟨l, h1, h2⟩ t, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, l, h1, h2⟩
      · obtain ⟨p, hp, h⟩ := fixedList_mem t x hx
        exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

theorem filter_class_le (c : Nat) :
    ((.AX :: paramRegs).filter (fun r => machineClass r == c)).length ≤ 8 ∧
      (c = 0 → ((.AX :: paramRegs).filter (fun r => machineClass r == c)).length ≤ 7) := by
  rcases c with _ | _ | c
  · exact ⟨by decide, fun _ => by decide⟩
  · exact ⟨by decide, fun h => absurd h (by decide)⟩
  · have : (List.filter (fun r => machineClass r == c + 2) (.AX :: paramRegs)) = [] :=
      List.filter_eq_nil_iff.2 fun r _ => by cases r <;> simp [machineClass]
    rw [this]
    exact ⟨by decide, fun h => absurd h (by omega)⟩

theorem filter_and_le (l : List mreg) (p q : mreg → Bool) :
    (l.filter (fun r => p r && q r)).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- The competing registers of a call's target temporary. -/
def callW (c : Nat) : List Nat :=
  ((.AX :: paramRegs).filter (fun r => machineClass r == c)).map machineIndex

/-- The competing registers of a tail call's target temporary. -/
def tailW (context : AllocationContext) (c : Nat) : List Nat :=
  ((.AX :: paramRegs ++ integerRemaining).filter
    (fun r => machineClass r == c && !context.reserved.any (regEqual r))).map machineIndex

theorem callW_length (c : Nat) : (callW c).length ≤ 8 := by
  unfold callW; rw [List.length_map]; exact (filter_class_le c).1

theorem available_preferred {context : AllocationContext}
    (h : Colorability.reservedAdmissible context) :
    available context integerPreferred = integerPreferred := by
  unfold Colorability.reservedAdmissible reservedWellFormed at h
  rw [List.all_eq_true] at h
  unfold available
  apply List.filter_eq_self.mpr
  intro r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro x hx hreg
  have := (Bool.and_eq_true _ _ ▸ h x hx).1
  obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp this
  rw [(Colorability.regEqual_iff r x).mp hreg, (Colorability.regEqual_iff x y).mp hxy] at hr
  cases y <;> simp [integerPreferred, integerRemaining] at hr hy

theorem tailW_length {context : AllocationContext} (h : Colorability.reservedAdmissible context)
    (c : Nat) (hc : 9 ≤ (Colorability.selectPool context c).length) :
    (tailW context c).length < (Colorability.selectPool context c).length := by
  unfold tailW
  rw [List.length_map, List.filter_append, List.length_append]
  have h1 := Nat.le_trans (filter_and_le (.AX :: paramRegs) (fun r => machineClass r == c)
    (fun r => !context.reserved.any (regEqual r))) (filter_class_le c).1
  by_cases hc0 : c = 0
  · subst hc0
    have h7 := Nat.le_trans (filter_and_le (.AX :: paramRegs) (fun r => machineClass r == 0)
      (fun r => !context.reserved.any (regEqual r))) ((filter_class_le 0).2 rfl)
    have he : integerRemaining.filter
        (fun r => machineClass r == 0 && !context.reserved.any (regEqual r)) =
        available context integerRemaining := by
      unfold available
      exact List.filter_congr fun r hr => by
        simp only [integerRemaining, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [he]
    simp only [Colorability.selectPool, registerPool, preferredRegisters, remainingRegisters]
    simp only [show ((0 : Nat) == 2) = false from rfl, show ((0 : Nat) == 0) = true from rfl]
    simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append]
    rw [available_preferred h]
    simp only [integerPreferred, List.length_cons, List.length_nil]
    omega
  · have he : integerRemaining.filter
        (fun r => machineClass r == c && !context.reserved.any (regEqual r)) = [] :=
      List.filter_eq_nil_iff.2 fun r hr => by
        simp only [integerRemaining, List.mem_cons, List.not_mem_nil, or_false] at hr
        have : machineClass r = 0 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        simp [this, Ne.symm hc0]
    rw [he, List.length_nil]
    omega

/-! ## Scratch temporaries are never live -/

open MemberOrigin in
theorem scratch_not_live {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction}
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness)
    (hpred : LivenessSound.PredWF (eliminateDeadCode initial L0).1) {spilled : IndexSet}
    {round n : Nat} {F : XFunction} {L : Liveness}
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L) {w : Nat} (hw : Scratch (eliminateDeadCode initial L0).1 w)
    (j : Nat) (c : List XInstruction)
    (hc : ∀ y ∈ c, ∃ (k : Nat) (b : XBlock), F.blocks[k]? = some b ∧ y ∈ b.instructions) :
    w ∉ c.foldr (liveBefore F) (L.after[j]?.getD {}) := by
  obtain ⟨k, b0, pre, ss, ds, it, ft, post, hb0, hsplit, hu⟩ := hw
  have hJt : w ∈ TempsDead.temps (.parmove ss ds it ft) := by
    rcases hu with rfl | rfl <;> simp [TempsDead.temps]
  obtain ⟨c0, hc0, y0, hy0, hv0⟩ := o_temps L0 k b0 hb0 _ (by rw [hsplit]; simp) w hJt
  have hothers := f_others hinit L0 hpred hround ⟨k, c0, hc0, y0, hy0, hv0⟩
  have hused : ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions,
      w ∉ instructionUses y := fun k b hb y hy huse =>
    hothers k b hb y hy (TempsDead.uses_others y w huse)
  intro hl
  rcases TempsDead.foldr_uses F c _ w hl with ⟨y, hy, huse⟩ | ha
  · obtain ⟨k, b, hb, hyb⟩ := hc y hy
    exact hused k b hb y hyb huse
  · obtain ⟨_, _, _, _, hB⟩ := ((LiveLeast.analyzeLiveness_live hL) j w).2 ha
    obtain ⟨k, b', hb', y, hy, huse⟩ := TempsDead.liveB_used hB
    exact hused k b' hb' y hy huse

/-! ## D1 for calls and tail calls -/

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat}

theorem D1Ctx.fixedV
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) : FixedV F.variables :=
  FixedV.ext (insertSpills_ext h.round_ok) (by rw [eliminateDeadCode_vars]; exact buildXTL_binv h.init)

theorem D1Ctx.post
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) : PostFixpoint F L :=
  analyzeLiveness_post F (predWF_of_sameCFG (sameCFG_insertSpills _ _ _ _ _ h.round_ok)
    (MemberOrigin.predWF_O h.types_ok h.init L0)) L h.live

/-- A register-fixed variable is its register's variable. -/
theorem D1Ctx.fixed_eq
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) {w : Nat} {r : mreg} (hw : (variableInfo F w).fixed = some (.R r)) :
    w = machineIndex r :=
  (D1Ctx.fixedV h).1 _ _ _ (fixedAt_of_variableInfo hw) ((D1Ctx.fixedV h).2 r).2

theorem D1Ctx.machine_fixed
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) (m : mreg) : (variableInfo F (machineIndex m)).fixed = some (.R m) :=
  variableInfo_of_fixedAt ((D1Ctx.fixedV h).2 m).2

/-- The arguments of an original call or tail call are fixed to its argument locations. -/
theorem D1Ctx.args_fixed
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) :
    CallSitesProof.CallV cfg F.variables J := by
  have h0 := fun b hb' => CallSitesProof.callV_of_blockOK (SlotBuild.buildXTL_blockOK h.init b hb')
  have hd := CallSitesProof.dce_callV (cfg := cfg) initial L0 h0
  obtain ⟨b0, hb0, hsplit⟩ := h.win.exp.orig
  exact CallSitesProof.callV_ext (insertSpills_ext h.round_ok)
    (hd j b0 hb0 J (by rw [hsplit]; simp))

/-- An argument competes only as one of the argument registers. -/
theorem D1Ctx.arg_reg
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) {sg : signature} {args : List Nat}
    (hargs : SlotBuild.FixedList F.variables (X86.Conventions1.loc_arguments cfg sg) args)
    {w : Nat} (hw : w ∈ args) :
    (variableInfo F w).fixed ≠ none ∧
      ∀ r, (variableInfo F w).fixed = some (.R r) → r ∈ paramRegs ∧ w = machineIndex r := by
  obtain ⟨p, hp, l, rfl, hl⟩ := fixedList_mem hargs w hw
  have hl' := variableInfo_of_fixedAt hl
  refine ⟨by rw [hl']; simp, fun r hr => ⟨?_, (D1Ctx.fixed_eq h) hr⟩⟩
  rw [hl'] at hr
  cases hr
  exact loc_arguments_regs cfg sg _ hp r rfl

/-- Fresh variables and scratch temporaries live at the end of a window that ends with no
equation are not unspillable. -/
theorem D1Ctx.no_unsp_live
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) (he : s'.equations = []) {w : Nat}
    (hun : ((buildInterference cfg F L).costs[w]?.getD {}).unspillable = true)
    (hlive : w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {})) : False := by
  rcases MemberOrigin.unsp_origin h.types_ok h.init L0 h.round_ok L w hun with hV | hS
  · have := SpillExpansion.d3_after h.rec_ok (MemberOrigin.predWF_O h.types_ok h.init L0)
      (sameCFG_insertSpills _ _ _ _ _ h.round_ok) (MemberOrigin.origVars h.types_ok h.init L0)
      h.win.exp h.win.run (L.after[j]?.getD {})
      (fun x hx _ => ((LiveLeast.analyzeLiveness_live h.live) j x).2 hx) w hlive hV
    simp [he, trimEquations, SpillExpansion.temps] at this
  · obtain ⟨b, hb, hbi⟩ := h.win.exp.block
    exact scratch_not_live h.init L0 (MemberOrigin.predWF_O h.types_ok h.init L0) h.round_ok
      h.live hS j Fpost (fun y hy => ⟨j, b, hb, by rw [hbi]; simp [hy]⟩) hlive

/-- **D1 for calls.** The target temporary competes with at most the argument registers of its
class and `AX`. -/
theorem d1_call : D1For IsCall := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨sg, tgt, args, res, rfl⟩ : ∃ sg tgt args res, J = .call sg tgt args res := by
    cases J <;> first | exact ⟨_, _, _, _, rfl⟩ | exact (hJ : False).elim
  have hx := h.win.exp
  obtain ⟨s0, sE, hr, hv0, hc0, hvE, hcE, hEq⟩ := D1Ctx.step h
  obtain ⟨heq0, hsz⟩ := call_run hr
  have heq : s'.equations = [] := by rcases hEq with e | e <;> rw [e]; exact heq0
  rw [hv0, ← hvE, hc0, ← hcE] at hsz
  have hu : s.variables.size ≤ u ∧ u < s'.variables.size := by
    rcases h.origin with h' | ⟨_, _, _, _, hp, _⟩
    · exact h'
    · cases hp
  rcases hsz with hsz | ⟨v, rfl, hsz, hcode⟩
  · omega
  have hU : u = s.variables.size := by omega
  have hseg : seg = [.reload v u, .call sg (.inl u) args res] := by
    have h2 := hx.code.2
    rw [hcode, hx.code.1, ← hU] at h2
    exact (List.append_cancel_left h2).symm
  subst hseg
  have hcv := (D1Ctx.args_fixed h)
  simp only [CallSitesProof.CallV] at hcv
  obtain ⟨hargs, m0, -, hres⟩ := hcv
  have hirr : ¬ Adj (buildInterference cfg F L) u u := h.irr u
  refine d1_of_cover (callW (nodeClass F (buildInterference cfg F L) u)) ?_
    (Nat.lt_of_le_of_lt (callW_length _) h.cap9)
  intro rank w hadj hcomp
  have hnb := call_neighbours h.live (D1Ctx.post h) h.loc hirr hadj
  have hmem : ∀ r, r ∈ (.AX :: paramRegs : List mreg) →
      machineClass r = nodeClass F (buildInterference cfg F L) u → w = machineIndex r →
      w ∈ callW (nodeClass F (buildInterference cfg F L) u) := by
    intro r hr hc hw
    subst hw
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hr, by simp [hc]⟩)
  rcases competes_cases hcomp with ⟨r, hr, hc, -⟩ | ⟨hf, hun, -⟩
  · have hwr := (D1Ctx.fixed_eq h) hr
    rcases hnb with hw | hw | ⟨hw, hnr⟩
    · rw [hw] at hr
      rw [(D1Ctx.machine_fixed h)] at hr
      cases hr
      exact hmem _ List.mem_cons_self hc hw
    · obtain ⟨-, h2⟩ := (D1Ctx.arg_reg h) hargs hw
      obtain ⟨h3, h4⟩ := h2 r hr
      exact hmem r (List.mem_cons_of_mem _ h3) hc h4
    · obtain ⟨b0, hb0, hsplit⟩ := hx.orig
      have := FixedRanges.fixed_live_core h.types_ok h.init h.live0 (.inr ⟨_, _, _, h.round_ok⟩)
        h.live hb0 hsplit rfl hx.segs hr
        (by rw [hwr]; exact MemberOrigin.machine_lt h.init L0 r) hw
      exact absurd this hnr
  · rcases hnb with hw | hw | ⟨hw, -⟩
    · rw [hw, (D1Ctx.machine_fixed h)] at hf; cases hf
    · exact absurd hf ((D1Ctx.arg_reg h) hargs hw).1
    · exact ((D1Ctx.no_unsp_live h) heq hun hw).elim

/-- **D1 for tail calls.** The target temporary competes with at most the argument registers of
its class, `AX` and the unreserved remaining integer registers; `R10` and `R11` stay free. -/
theorem d1_tailcall : D1For IsTailcall := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨sg, tgt, args, rfl⟩ : ∃ sg tgt args, J = .tailcall sg tgt args := by
    cases J <;> first | exact ⟨_, _, _, rfl⟩ | exact (hJ : False).elim
  have hx := h.win.exp
  obtain ⟨s0, sE, hr, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
  obtain ⟨-, hsz⟩ := tailcall_run hr
  rw [hv0, ← hvE, hc0, ← hcE] at hsz
  have hu : s.variables.size ≤ u ∧ u < s'.variables.size := by
    rcases h.origin with h' | ⟨_, _, _, _, hp, _⟩
    · exact h'
    · cases hp
  rcases hsz with hsz | ⟨v, rfl, hsz, hcode⟩
  · omega
  have hU : u = s.variables.size := by omega
  have hseg : seg = [.reload v u, .tailcall sg (.inl u) args] := by
    have h2 := hx.code.2
    rw [hcode, hx.code.1, ← hU] at h2
    exact (List.append_cancel_left h2).symm
  subst hseg
  have hargs := (D1Ctx.args_fixed h)
  simp only [CallSitesProof.CallV] at hargs
  have hirr : ¬ Adj (buildInterference cfg F L) u u := h.irr u
  refine d1_of_cover (tailW context (nodeClass F (buildInterference cfg F L) u)) ?_
    (tailW_length h.adm _ h.cap9)
  intro rank w hadj hcomp
  have hnb := tailcall_neighbours h.live (D1Ctx.post h) h.loc hirr hadj
  rcases competes_cases hcomp with ⟨r, hr, hc, hres⟩ | ⟨hf, -, -⟩
  · have hin : r ∈ (.AX :: paramRegs ++ integerRemaining : List mreg) := by
      rcases hnb with ⟨m, hm, hw⟩ | hw
      · rw [hw, (D1Ctx.machine_fixed h)] at hr
        cases hr
        rcases List.mem_cons.1 hm with rfl | hm
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ hm
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (((D1Ctx.arg_reg h) hargs hw).2 r hr).1)
    rw [(D1Ctx.fixed_eq h) hr]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hin, by simp [hc, hres]⟩)
  · rcases hnb with ⟨m, -, hw⟩ | hw
    · rw [hw, (D1Ctx.machine_fixed h)] at hf; cases hf
    · exact absurd hf ((D1Ctx.arg_reg h) hargs hw).1

end

end CompCert4Lean.Allocator.Complete.D1Call
