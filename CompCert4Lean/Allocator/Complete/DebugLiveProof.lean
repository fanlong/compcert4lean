import CompCert4Lean.Allocator.Complete.LiveDestProof

set_option autoImplicit false

/-!
# Debug annotations: kept operands are live at the annotation

`debugLive`: in a non-entry block of the final round whose round-0 block is a debug annotation
followed by a branch, every operand of the final annotation is in `liveAt` at it. Dead-code
elimination keeps an operand only if it is live across the annotation in round-0 liveness
(`elim_dbg`); spilling kills the operands' equations before the annotation (`step_dbg`), so at the
block's end an operand has no equation, and `LiveDestProof.transfer_at` with
`LiveDestProof.good_direct` puts it in the final live-out set.
-/

namespace CompCert4Lean.Allocator.Complete.DebugLiveProof

open CompCert4Lean.Allocator.Complete LivenessSound SpillIncoming LiveDestProof BudgetAnnotation
open CompCert4Lean.Common.AST CompCert4Lean.Backend
open CompCert4Lean.Allocator.Complete.ShapeWebsProof (Run Run.bind Run.pure Run.mono Run.modify run_trim
  run_emitSpill run_forM_emit)

/-! ## Elimination -/

theorem keep_go (keep : builtin_arg Nat → Bool) :
    ∀ (dropped l : List (builtin_arg Nat)) (a : builtin_arg Nat),
      a ∈ keepDebugArguments.go keep dropped l → keep a = true
  | _, [], a, h => by simp [keepDebugArguments.go] at h
  | dropped, b :: l, a, h => by
      unfold keepDebugArguments.go at h
      split at h
      · rename_i hc
        rcases List.mem_cons.1 h with rfl | h
        · simp only [Bool.and_eq_true] at hc; exact hc.1
        · exact keep_go keep [] l a h
      · exact keep_go keep _ l a h

theorem mem_params_args {v : Nat} : ∀ {args : List (builtin_arg Nat)},
    v ∈ params_of_builtin_args args → ∃ a ∈ args, v ∈ params_of_builtin_arg a
  | [], h => by simp [params_of_builtin_args] at h
  | a :: args, h => by
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at h
      rcases h with h | h
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨b, hb, hv⟩ := mem_params_args (args := args) h
        exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩

/-- Eliminating a debug block keeps the operands live across the annotation. -/
theorem elim_dbg (I : XFunction) (A0 : IndexSet) {k t ty} (args : List (builtin_arg Nat))
    (res : builtin_res Nat) (s : Backend.RTL.node) :
    ∃ args', eliminateBlock I [.builtin (.EF_debug k t ty) args res, .branch s] A0 =
        [.builtin (.EF_debug k t ty) args' res, .branch s] ∧
      ∀ v ∈ params_of_builtin_args args', v ∈ A0 ∧ v ∉ params_of_builtin_res res := by
  refine ⟨keepDebugArguments (fun a => (params_of_builtin_arg a).all
    (setRemove (params_of_builtin_res res) A0).contains) args, ?_, fun v hv => ?_⟩
  · rw [KeyFinishProof.elimBlock_cons, KeyFinishProof.elimBlock_cons]
    simp [eliminateBlock, eliminateInstruction, liveBefore]
  · obtain ⟨a, ha, hva⟩ := mem_params_args hv
    have hk := keep_go _ [] args a ha
    simp only [List.all_eq_true] at hk
    exact (mem_setRemove _ _ _).1 (contains_iff.1 (hk v hva))

/-! ## Spilling -/

/-- Rewriting a debug annotation: it is emitted with a saved result and followed by the result's
spills; its operands' equations are gone. -/
def DbgR (sp : IndexSet) (ef : external_function) (args : List (builtin_arg Nat))
    (res : builtin_res Nat) (s s' : SpillState) : Prop :=
  Inv sp s → ∃ r' sps, s'.code.toList = s.code.toList ++ (.builtin ef args r' :: sps) ∧
    (∀ x ∈ params_of_builtin_res r', x ∈ params_of_builtin_res res ∨ s.variables.size ≤ x) ∧
    (∀ y ∈ sps, ∃ t v, y = .spill t v ∧ v ∈ params_of_builtin_res res) ∧
    ∀ e ∈ s'.equations, e.value ∉ params_of_builtin_args args ∨ e.value ∈ params_of_builtin_res res

theorem run_dbg (sp : IndexSet) (age : Nat) {k t ty} (args : List (builtin_arg Nat))
    (res : builtin_res Nat) :
    Run (spillInstruction sp age (.builtin (.EF_debug k t ty) args res))
      (fun s _ s' => DbgR sp (.EF_debug k t ty) args res s s') := by
  unfold spillInstruction
  dsimp only
  refine (Run.bind (run_trim age) fun _ => Run.bind (kills _) fun _ => Run.bind (sb sp res) fun p =>
    Run.bind (run_emitSpill _) fun _ => run_forM_emit p.2).mono
    fun s _ s' ⟨_, s1, h1, _, s2, h2, p, s3, h3, _, s4, h4, h5⟩ => ?_
  subst h1 h4 h5
  intro hI
  obtain ⟨hc2, hv2, he2⟩ := h2
  have hI1 : Inv sp { s with equations := trimEquations 3 age s.equations } := fun e he => by
    obtain ⟨e', h1, h2, h3⟩ := mem_trim 3 age _ e he
    exact ⟨h3 ▸ (hI e' h1).1, h2 ▸ (hI e' h1).2⟩
  have hI2 : Inv sp s2 := fun e hm => by
    rw [hv2]; exact hI1 e (he2 e hm).1
  obtain ⟨-, hc3, hs3, he3, hr3, ha3⟩ := h3 hI2
  have hsz : s2.variables.size = s.variables.size := by rw [hv2]
  refine ⟨p.1, p.2, by simp [hc3, hc2], fun x hx => ?_, ha3, fun e he => ?_⟩
  · rcases hr3 x hx with h | h
    · exact .inl h
    · exact .inr (by omega)
  · rcases he3 e he with ⟨hm, -, -⟩ | h
    · exact .inl (he2 e hm).2.1
    · exact .inr h

theorem step_dbg (sp : IndexSet) (age : Nat) (st : Bool) {k t ty} (args : List (builtin_arg Nat))
    (res : builtin_res Nat) :
    Run (spillStep sp age st (.builtin (.EF_debug k t ty) args res))
      (fun s _ s' => DbgR sp (.EF_debug k t ty) args res s s') := by
  cases st
  · exact run_dbg sp age args res
  · refine (Run.bind (Run.modify _) fun _ => Run.bind (run_dbg sp age args res) fun _ =>
      Run.modify _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, h3⟩ => ?_
    subst h1 h3
    intro _
    obtain ⟨r', sps, hc, hr, ha, -⟩ := h2 (inv_nil sp s)
    exact ⟨r', sps, hc, hr, ha, fun e he => by cases he⟩

theorem step_branch (sp : IndexSet) (age : Nat) (st : Bool) (n : Backend.RTL.node) :
    Run (spillStep sp age st (.branch n)) (fun s _ s' =>
      s'.code.toList = s.code.toList ++ [.branch n] ∧
        ∀ e ∈ s'.equations, ∃ e' ∈ s.equations, e'.value = e.value) := by
  have hb : Run (spillInstruction sp age (.branch n)) (fun s _ s' =>
      s'.code.toList = s.code.toList ++ [.branch n] ∧
        ∀ e ∈ s'.equations, ∃ e' ∈ s.equations, e'.value = e.value) := by
    unfold spillInstruction
    dsimp only
    refine (Run.bind (run_trim age) fun _ => run_emitSpill _).mono fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
    subst h1 h2
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨e', h, h', -⟩ := mem_trim 3 age _ e he
    exact ⟨e', h, h'⟩
  cases st
  · exact hb
  · refine (Run.bind (Run.modify _) fun _ => Run.bind hb fun _ => Run.modify _).mono
      fun s _ s' ⟨_, s1, h1, _, s2, h2, h3⟩ => ?_
    subst h1 h3
    exact ⟨h2.1, fun e he => by cases he⟩

theorem head_split {pre post rest : List XInstruction} {x y : XInstruction}
    (h : pre ++ x :: post = y :: rest) (hx : x ∉ rest) : pre = [] ∧ x = y ∧ post = rest := by
  cases pre with
  | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
  | cons z pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [← h.2]; simp) hx

/-! ## Assembly -/

open EntryLiveRoots EntryBlockProof SpillLiveness in
/-- **Debug operands are live at the annotation.** In a non-entry block of the final round whose
round-0 block is a debug annotation and a branch, every operand of the final annotation is in
`liveAt` at it. -/
theorem debugLive (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    ∀ t, allocateTrace cfg context f = .ok t →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ pre x post, b.instructions = pre ++ x :: post →
    ∀ kind text targs xargs xres, x = .builtin (.EF_debug kind text targs) xargs xres →
    (∃ bI args res s, t.initial.blocks[i]? = some bI ∧
      bI.instructions = [.builtin (.EF_debug kind text targs) args res, .branch s]) →
    ∀ v ∈ params_of_builtin_args xargs, v ∈ ShapeKeys.liveAt t i b.instructions pre.length := by
  intro t ht i b hb hi pre x post hxs kind text targs xargs xres hx hI v hv
  obtain ⟨bI, args, res, s, hbI, hbIi⟩ := hI
  unfold ShapeKeys.liveAt
  rw [hxs, List.drop_left]
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -, hsh0⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hinit
  obtain ⟨hpf0, hpfF, hcfgF⟩ := trace_liveness cfg context f t ht hpred0
  have hbelow := LiveLeast.analyzeLiveness_live hL0
  obtain ⟨hwfD, -, -, hentryD, -⟩ := eliminateDeadCode_wf _ _ hwf0 hno0
  have hshD := LTLReady.eliminateDeadCode_emitShape _ t.initialLiveness hsh0
  have hcfgD := sameCFG_eliminateDeadCode t.initial t.initialLiveness
  have hpredD := predWF_of_sameCFG hcfgD hpred0
  obtain ⟨R, P, Iarr, entry, locs, code0, hsplit0, -, -, hentry0, -, hlast0, -⟩ := buildXTL_entry hinit
  have hentry : ∀ b, t.initial.blocks[t.initial.entry]? = some b → b.predecessors = [] := by
    intro b hb
    rw [hentry0, hlast0] at hb
    cases hb
    rfl
  have hpc : ∀ j b, t.initial.blocks[j]? = some b → j ≠ t.initial.entry →
      ParmCall b.instructions := by
    intro j bj hbj hj
    obtain ⟨R', P', I', hs', hsize', hblk⟩ := buildXTL_blocks hinit
    rw [hsplit0] at hs'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl⟩ := hs'
    have hjlt : j < Iarr.size := by
      have := (Array.getElem?_eq_some_iff.1 hbj).1
      rw [hentry0] at hj
      omega
    obtain ⟨b', ts, code, ts', hb', -, hcode, -, -, -, hmk, -⟩ := hblk j hjlt
    rw [hbj] at hb'
    cases hb'
    rw [hcode]
    exact makeBlock_parmCall hmk
  have hfin := TraceConflicts.trace_final ht
  have hiI : i ≠ t.initial.entry := by
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, hentryD] at hi; exact hi
    · rw [(ShapeMatching.insertSpills_rel _ _ _ hs).entry, hentryD] at hi; exact hi
  have hA0 := fun v (hv : v ∈ t.initialLiveness.after[i]?.getD {}) =>
    liveA_D t.initial t.initialLiveness hpf0 hbelow hpred0 hentry hpc hv
  obtain ⟨args', hel, hargs⟩ := elim_dbg t.initial (t.initialLiveness.after[i]?.getD {})
    (k := kind) (t := text) (ty := targs) args res s
  have hb0 : (eliminateDeadCode t.initial t.initialLiveness).1.blocks[i]? =
      some (eliminatedBlock t.initial t.initialLiveness i bI) := by
    rw [eliminateDeadCode_blocks, hbI]; rfl
  have hb0i : (eliminatedBlock t.initial t.initialLiveness i bI).instructions =
      [.builtin (.EF_debug kind text targs) args' res, .branch s] := by
    show eliminateBlock _ bI.instructions _ = _
    rw [hbIi, hel]
  have hnot : ∀ rest : List XInstruction, (∀ y ∈ rest, ∃ t v, y = .spill t v) →
      x ∉ rest ++ [.branch s] := by
    intro rest hrest hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨_, _, he⟩ := hrest x hm
      rw [hx] at he; cases he
    · rw [List.mem_singleton, hx] at hm; cases hm
  rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
  · rw [hg] at hb hpfF ⊢
    rw [hb0] at hb
    cases hb
    rw [hb0i] at hxs
    obtain ⟨rfl, rfl, rfl⟩ := head_split hxs.symm (hnot [] (by simp))
    simp only [XInstruction.builtin.injEq, true_and] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨hvA, hvr⟩ := hargs v hv
    obtain ⟨b', hb', k, hk, hl⟩ := hA0 v hvA
    exact lb_builtin_keep _ ((hpfF i b' hb').1 k hk v (liveB_post hpfF hl)) hvr
  · have hfs := fixedStack_ext (XTLFixed.insertSpills_ext hs)
    have hcfg : SameCFG t.function.blocks (eliminateDeadCode t.initial t.initialLiveness).1.blocks :=
      fun k => (hcfgF k).trans (hcfgD k).symm
    obtain ⟨rec, hsize, hr⟩ := runs_exist hs hpredD hwfD hshD
    have hiD : i < (eliminateDeadCode t.initial t.initialLiveness).1.blocks.size := by
      rw [← hsize]; exact (Array.getElem?_eq_some_iff.1 hb).1
    obtain ⟨⟨b0, bF, hb0', hbF, hc0, hrun, hins, hs0, -, -⟩, -, hP⟩ := hr i hiD
    rw [hb] at hbF
    cases hbF
    rw [hb0] at hb0'
    cases hb0'
    have hrun' := hrun
    rw [hb0i] at hrun'
    obtain ⟨s1, h1, h2⟩ := OperandChainsProof.forM_run_cons hrun'
    obtain ⟨s2, h3, h4⟩ := OperandChainsProof.forM_run_cons h2
    obtain ⟨-, rfl⟩ := OperandChainsProof.run_pure h4
    obtain ⟨r', sps, hc1, hr1, ha1, he1⟩ := step_dbg sp _ _ args' res (rec i).1 () s1 h1 hP
    obtain ⟨hc2, he2⟩ := step_branch sp _ _ s s1 () _ h3
    have hcode : b.instructions = .builtin (.EF_debug kind text targs) args' r' :: (sps ++ [.branch s]) := by
      rw [hins, hc2, hc1, hc0]; simp
    rw [hcode] at hxs
    obtain ⟨rfl, rfl, rfl⟩ := head_split hxs.symm
      (hnot sps fun y hy => by obtain ⟨t, w, h, -⟩ := ha1 y hy; exact ⟨t, w, h⟩)
    simp only [XInstruction.builtin.injEq, true_and] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨hvA, hvr⟩ := hargs v hv
    -- at the block's end `v` has no equation, so it is live out
    obtain ⟨s1', bF, hbF, -, hr2, -, c, hc, hg⟩ := transfer_at hr hpredD hwfD hshD hfs hpfF hcfg hb0
      (pre := (eliminatedBlock t.initial t.initialLiveness i bI).instructions) (suf := [])
      (List.append_nil _).symm
    obtain ⟨-, rfl⟩ := OperandChainsProof.run_pure hr2
    rw [hb] at hbF
    cases hbF
    have hc' : c = [] := by
      rw [hins] at hc
      simpa using hc
    subst hc'
    have hvL : v ∈ t.liveness.after[i]?.getD {} :=
      good_direct (hg _ (fun u hu => hA0 u hu) v hvA) (.inr fun e he hev => by
        obtain ⟨e', he', hval⟩ := he2 e he
        rcases he1 e' he' with h | h
        · rw [hval, hev] at h; exact h hv
        · rw [hval, hev] at h; exact hvr h)
    have hvN : v < (rec i).1.variables.size := by
      obtain ⟨b', hb', k, hk, hl⟩ := hA0 v hvA
      have := liveB_lt hwfD hl
      omega
    refine lb_builtin_keep _ ?_ fun hm => ?_
    · show v ∈ LB _ (sps ++ [.branch s]) _
      rw [lb_append]
      exact lb_spills _ ha1 hvL hvr
    · rcases hr1 v hm with h | h
      · exact hvr h
      · omega

end CompCert4Lean.Allocator.Complete.DebugLiveProof
