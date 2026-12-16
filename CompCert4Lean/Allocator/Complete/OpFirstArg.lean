import CompCert4Lean.Allocator.Complete.KeyTypesMovesProof
import CompCert4Lean.Allocator.Complete.KeyFinishProof
import CompCert4Lean.Allocator.Complete.EntryLiveRoots
import CompCert4Lean.Allocator.Complete.SpillPreserve

set_option autoImplicit false

/-!
# Operation arguments are not stack-fixed

`o_op_first'`: after dead-code elimination of the initial XTL, no argument of an operation is
fixed to a stack slot. `makeBlock` gives an operation the range roots of its RTL arguments
(unfixed), machine registers its constraints name, or a fresh temporary (`makeBlock_ops`); the
entry block has no operation, and dead-code elimination keeps an operation verbatim or drops it.
`o_op_first` is the form `DegenerateBuild` uses.
-/

namespace CompCert4Lean.Allocator.Complete.OpFirstArg

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady CompCert4Lean.Allocator.Complete.AsmgenXC
open CompCert4Lean.Allocator.Complete.AsmgenBuild
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix run_bind run_pure run_throw run_lift
  run_fixedPairs)
open CompCert4Lean.Allocator.Complete.XTLFixed (BInv)
open CompCert4Lean.Allocator.Complete.KeyTypesMovesProof (MR)
open CompCert4Lean.Allocator.Complete.LivenessSound (eliminateBlock)

/-- Every argument of `y`, if it is an operation, is unfixed or a machine register. -/
def NS (V : Array Variable) (y : XInstruction) : Prop :=
  ∀ o as r, y = .op o as r → ∀ a ∈ as, (∃ t, Un V a t) ∨ MR V a

theorem ns_moves {V : Array Variable} {S D : List Nat} {c : List XInstruction}
    (h : moveList S D = .ok c) : ∀ y ∈ c, NS V y := by
  intro y hy o as r e
  obtain ⟨i, x, d, -, -, -, rfl⟩ := KeyFinishProof.moveList_get h y hy
  cases e

theorem ns_parallel {V : Array Variable} {S D : List Nat} {s s' : BuildState}
    {c : List XInstruction} (h : (parallel S D).run s = .ok (c, s')) : ∀ y ∈ c, NS V y := by
  obtain ⟨-, -, hsh⟩ := EntryBlockProof.run_parallel S D h
  intro y hy o as r e
  subst e
  rcases hsh with ⟨-, rfl⟩ | ⟨x, d, rfl, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
  · cases hy
  · split at hy
    · cases hy
    · simp at hy
  · simp at hy

theorem mem_constrain : ∀ (vs : List Nat) (cs : List (Option mreg)) (a : Nat),
    a ∈ constrainRegisters vs cs → a ∈ vs ∨ ∃ m, a = machineIndex m := by
  intro vs cs a h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  rcases KeyFinishProof.constrainRegisters_get vs cs i a hi with h | h
  · exact .inl (List.mem_of_getElem? h)
  · exact .inr h

/-- **The operations `makeBlock` emits** take unfixed variables and machine registers. -/
theorem makeBlock_ops {cfg : CompCert4Lean.Config.CompilerConfig} {f : RTL.function}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo}
    (i : RTL.instruction) (hroots : RootsOK types R info)
    {s s' : BuildState} {code : List XInstruction} (hs : BInv s)
    (hp : Prefix R.variables s.variables)
    (h : (makeBlock cfg f.fn_sig types R info i).run s = .ok (code, s')) :
    ∀ y ∈ code, NS s'.variables y := by
  have hP : Prefix s.variables s'.variables :=
    (XTLFixed.pres_unfold.mp (EntryBlockProof.g_makeBlock s.variables cfg f.fn_sig types R info i)
      s ⟨hs, Prefix.refl _⟩ code s' h).2
  have hmx : ∀ m, MR s'.variables (machineIndex m) :=
    fun m => KeyTypesMovesProof.mr_fx ((machine_fx hs m).mono hP)
  have nop : ∀ {y : XInstruction}, (∀ o as r, y ≠ .op o as r) → NS s'.variables y :=
    fun hy o as r e => absurd e (hy o as r)
  unfold makeBlock at h
  simp only at h
  split at h
  rotate_left
  · obtain ⟨u, s1, h1, _⟩ := run_bind h; exact (run_throw h1).elim
  rename_i hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hcu, -⟩ := hchk
  have U0 : ∀ r ∈ RTL.instr_uses i,
      Un s'.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
    fun r hr => ((hroots.use r (hcu r hr)).mono hp).mono hP
  clear hcu
  split at h
  case h_3 op args d sc hnm =>
    have hsrc : ∀ a ∈ args.map (fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)),
        (∃ t, Un s'.variables a t) ∨ MR s'.variables a := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      exact .inl ⟨_, U0 r (by simpa [RTL.instr_uses] using hr)⟩
    have hcon : ∀ a ∈ constrainRegisters (args.map (fun r => rangeRoot R.parents
        ((info.before[regKey r]?).getD 0))) (operationConstraints op).1,
        (∃ t, Un s'.variables a t) ∨ MR s'.variables a := by
      intro a ha
      rcases mem_constrain _ _ a ha with ha | ⟨m, rfl⟩
      · exact hsrc a ha
      · exact .inr (hmx m)
    generalize constrainRegisters (args.map fun r => rangeRoot R.parents
      ((info.before[regKey r]?).getD 0)) (operationConstraints op).1 = cs at h hcon
    split at h
    · obtain ⟨t, s1, h1, h⟩ := run_bind h
      obtain ⟨ut, p1⟩ := fresh_un _ h1
      rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with ((hy | rfl) | hy) | rfl
      · exact ns_moves hm1 y hy
      · intro o' as' r' e
        cases e
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact .inl ⟨_, ut⟩
        · exact hcon a (List.mem_of_mem_tail ha)
      · exact ns_moves hm2 y hy
      · exact nop fun _ _ _ e => nomatch e
    · rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with ((hy | rfl) | hy) | rfl
      · exact ns_moves hm1 y hy
      · intro o' as' r' e
        cases e
        exact hcon
      · exact ns_moves hm2 y hy
      · exact nop fun _ _ _ e => nomatch e
  case h_2 a d sc =>
    obtain ⟨c1, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨hm, rfl⟩ := run_lift h1
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ns_moves hm y hy
    · exact nop fun _ _ _ e => nomatch e
  case h_6 sg ros args d sc =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨res, s2, h2, h⟩ := run_bind h
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨c2, s4, h4, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with ((hy | rfl) | hy) | rfl
    · exact ns_parallel h3 y hy
    · exact nop fun _ _ _ e => nomatch e
    · exact ns_parallel h4 y hy
    · exact nop fun _ _ _ e => nomatch e
  case h_7 sg ros args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ns_parallel h3 y hy
    · exact nop fun _ _ _ e => nomatch e
  case h_8 ef args res sc =>
    obtain ⟨c1, s3, h3, hA⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_lift h3
    obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
    obtain ⟨hm2, rfl⟩ := run_lift h4
    obtain ⟨rfl, rfl⟩ := run_pure hB
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with ((hy | rfl) | hy) | rfl
    · exact ns_moves hm1 y hy
    · exact nop fun _ _ _ e => nomatch e
    · exact ns_moves hm2 y hy
    · exact nop fun _ _ _ e => nomatch e
  case h_12 a =>
    obtain ⟨res, s1, h1, h⟩ := run_bind h
    obtain ⟨c, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ns_parallel h2 y hy
    · exact nop fun _ _ _ e => nomatch e
  all_goals
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    first
      | (subst hy; exact nop fun _ _ _ e => nomatch e)
      | (rcases hy with rfl | rfl <;> exact nop fun _ _ _ e => nomatch e)

/-- Dead-code elimination keeps an operation verbatim. -/
theorem op_elim (F : XFunction) {x y : XInstruction} {A : IndexSet}
    (h : y ∈ eliminateInstruction F x A) {o : operation} {as : List Nat} {r : Nat}
    (hy : y = .op o as r) : x = y := by
  subst hy
  cases x with
  | op o' as' r' =>
      simp only [eliminateInstruction] at h
      split at h
      · simp only [List.mem_singleton] at h; exact h.symm
      · cases h
  | move a d =>
      simp only [eliminateInstruction] at h
      split at h
      · simp at h
      · cases h
  | load c ad as' d =>
      simp only [eliminateInstruction] at h
      split at h
      · simp at h
      · cases h
  | parmove ss ds it ft =>
      rcases SpillPreserve.eliminateInstruction_cases F _ A _ h with h1 | h1 |
          ⟨ss', ds', it', ft', heq, hc⟩
      · cases h1
      · simp [SpillPreserve.erase] at h1
      · rcases hc with ⟨_, _, -, h2⟩ | ⟨_, -, h2⟩ <;> cases h2
  | builtin ef as' res =>
      cases ef <;> simp [eliminateInstruction] at h
  | _ => simp [eliminateInstruction] at h

theorem fixedStack_of {V : Array Variable} {F : XFunction} (hP : Prefix V F.variables) {a : Nat}
    (h : (∃ t, Un V a t) ∨ MR V a) : fixedStack F a = false := by
  rcases h with ⟨t, ht⟩ | ⟨m, hm⟩
  · have e : F.variables[a]? = some { type := t } := by
      rw [hP.2 a (Array.getElem?_eq_some_iff.1 ht).1]; exact ht
    unfold fixedStack variableInfo; rw [e]; rfl
  · have := hP.fixedAt hm
    unfold XTLFixed.fixedAt at this
    unfold fixedStack variableInfo
    cases hx : F.variables[a]? with
    | none => rw [hx] at this; cases this
    | some x => rw [hx] at this; simp only [Option.bind_some] at this; simp [this]

/-- **No operation argument is stack-fixed** after dead-code elimination of the initial XTL. -/
theorem o_op_first' {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction}
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) :
    ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      ∀ x ∈ b.instructions, ∀ (o : operation) (as : List Nat) (r : Nat), x = .op o as r → ∀ a ∈ as, fixedStack (eliminateDeadCode initial L0).1 a = false := by
  intro k b hb y hy o as r hyo a ha
  rw [LivenessSound.eliminateDeadCode_blocks] at hb
  cases hX : initial.blocks[k]? with
  | none => rw [hX] at hb; cases hb
  | some bX =>
  rw [hX] at hb
  simp only [Option.map_some, Option.some.injEq] at hb
  subst hb
  obtain ⟨x, hx, A', hy'⟩ := SpillPreserve.mem_eliminateBlock initial _ _ y hy
  have hxy := op_elim initial hy' hyo
  subst hxy
  subst hyo
  obtain ⟨R, P, I, hsplit, hsize, hblk⟩ := EntryLiveRoots.buildXTL_blocks hinit
  by_cases hk : k < I.size
  · obtain ⟨b1, tk, code, tk', hb1, -, hins, -, hBI, hpre, hmk, hpost⟩ := hblk k hk
    rw [hX] at hb1; cases hb1
    rw [hins] at hx
    have := makeBlock_ops (f := source) _
      (AsmgenBuildXTL.roots_of (BuiltinFacts.splitLiveRanges_types hsplit) k) hBI hpre hmk
      _ hx o as r rfl a ha
    exact fixedStack_of hpost this
  · obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, -, -, hlast, -, -, -, -, hshape, -⟩ :=
      EntryBlockProof.buildXTL_entry hinit
    rw [hsplit] at hs0
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
    obtain ⟨rfl, rfl, rfl⟩ := hs0
    have hk' : k = I.size := by
      have := (Array.getElem?_eq_some_iff.1 hX).1
      omega
    subst hk'
    rw [hlast] at hX
    simp only [Option.some.injEq] at hX
    subst hX
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · rcases hshape with ⟨-, rfl⟩ | ⟨x', y', -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
      · cases hx
      · split at hx
        · cases hx
        · simp at hx
      · simp at hx
    · cases hx

/-- `o_op_first'` for the first argument of a two-address operation, the form
`DegenerateBuild` uses. -/
theorem o_op_first {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction}
    (_htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) :
    ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      ∀ x ∈ b.instructions, ∀ (o : operation) (first : Nat) (_rest : List Nat) (r : Nat),
      x = .op o (first :: _rest) r → twoAddress o = true → first ≠ r →
      fixedStack (eliminateDeadCode initial L0).1 first = false :=
  fun k b hb x hx o first _ r e _ _ =>
    o_op_first' hinit L0 k b hb x hx o _ r e first List.mem_cons_self

end CompCert4Lean.Allocator.Complete.OpFirstArg
