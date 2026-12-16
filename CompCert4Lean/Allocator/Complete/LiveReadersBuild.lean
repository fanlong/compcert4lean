import CompCert4Lean.Allocator.Complete.LiveReadersProof
import CompCert4Lean.Allocator.Complete.EntryLiveRoots
import CompCert4Lean.Allocator.Complete.MemberOrigin

set_option autoImplicit false

/-!
# `LiveReaders` for the spill rounds of `buildXTL` output

`buildXTL` follows every parallel move of a non-entry block by the call or return that reads
its destinations, pairs its sources with its destinations, emits two-address operations whose
first argument is the result or whose result is not among the rest, and emits no spill code.
Its entry block holds at most a parallel move and a branch, and is nobody's successor. These are
the shape hypotheses of `LiveReadersProof.liveReaders`.
-/

namespace CompCert4Lean.Allocator.Complete.LiveReadersBuild

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete LivenessSound LiveReadersProof
open CompCert4Lean.Allocator.Complete.ShapeMatching

/-- Not a parallel move. -/
def NotPM (y : XInstruction) : Prop := ∀ srcs ds it ft, y ≠ .parmove srcs ds it ft

/-- What `liveReaders` asks of every original instruction. -/
def Plain (y : XInstruction) : Prop := TwoOK y ∧ isSpillCode y = false

/-- Plain instructions, none a parallel move. -/
def Flat (c : List XInstruction) : Prop := ∀ y ∈ c, NotPM y ∧ Plain y

/-- A block shape for `liveReaders`. -/
def Good (c : List XInstruction) : Prop := PC c ∧ ∀ y ∈ c, Plain y

theorem flat_append {a b : List XInstruction} (ha : Flat a) (hb : Flat b) : Flat (a ++ b) :=
  fun y hy => (List.mem_append.1 hy).elim (ha y) (hb y)

theorem flat_single {y : XInstruction} (h1 : NotPM y) (h2 : Plain y) : Flat [y] := by
  intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨h1, h2⟩

theorem pc_cons {y : XInstruction} {c : List XInstruction} (hy : NotPM y) (h : PC c) : PC (y :: c) := by
  intro c1 srcs ds it ft c2 hc
  cases c1 with
  | nil => simp only [List.nil_append, List.cons.injEq] at hc; exact absurd hc.1 (hy _ _ _ _)
  | cons x c1 => exact h c1 srcs ds it ft c2 (List.cons.inj hc).2

theorem pc_append_flat : ∀ {a b : List XInstruction}, Flat a → PC b → PC (a ++ b)
  | [], _, _, hb => hb
  | y :: a, _, ha, hb => pc_cons (ha y (by simp)).1
      (pc_append_flat (fun z hz => ha z (by simp [hz])) hb)

theorem pc_flat {a : List XInstruction} (ha : Flat a) : PC a := by
  have := pc_append_flat (b := []) ha (fun c1 _ _ _ _ c2 h => by simp at h)
  simpa using this

theorem pc_parmove {srcs ds : List Nat} {it ft : Nat} {c : List XInstruction}
    (hlen : srcs.length = ds.length)
    (hds : ∀ (f : XFunction) (T : IndexSet), ∀ d ∈ ds, d ∈ c.foldr (liveBefore f) T) (h : PC c) :
    PC (.parmove srcs ds it ft :: c) := by
  intro c1 srcs' ds' it' ft' c2 hc
  cases c1 with
  | nil =>
      simp only [List.nil_append, List.cons.injEq, XInstruction.parmove.injEq] at hc
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hc
      exact ⟨hlen, hds⟩
  | cons x c1 => exact h c1 srcs' ds' it' ft' c2 (List.cons.inj hc).2

theorem flat_moveList {a b : List Nat} {r : List XInstruction} (h : moveList a b = .ok r) : Flat r := by
  intro y hy
  obtain ⟨x, z, -, -, rfl⟩ := (EntryLiveRoots.moveList_mem h).2.1 y hy
  exact ⟨fun _ _ _ _ h => (nomatch h), by simp [Plain, TwoOK, isSpillCode]⟩

theorem ret_moveList (a b : List Nat) : Ret (liftM (moveList a b) : BuildM _) Flat :=
  ret_liftM fun _ h => flat_moveList h

/-- `parallel` emits plain moves, or one parallel move pairing its arguments. -/
def ParOut (a b : List Nat) (r : List XInstruction) : Prop :=
  Flat r ∨ (a.length = b.length ∧ ∃ it ft, r = [.parmove a b it ft])

theorem ret_parallel (a b : List Nat) : Ret (parallel a b) (ParOut a b) := by
  unfold parallel
  simp only
  split
  · rename_i hlen
    split
    · exact ret_pure (.inl (by simp [Flat]))
    · exact ret_liftM fun _ h => .inl (flat_moveList h)
    · exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun _ _ =>
        ret_pure (.inr ⟨by simpa using hlen, _, _, rfl⟩)
  · exact Ret.bind (ret_throw _ (fun _ => False)) fun _ h => h.elim

theorem good_parallel {a b : List Nat} {P : List XInstruction} (hP : ParOut a b P) {y : XInstruction}
    {R : List XInstruction} (hy : NotPM y) (hyp : Plain y)
    (hb : ∀ (f : XFunction) (T : IndexSet), ∀ d ∈ b, d ∈ liveBefore f y T) (hR : Good R) :
    Good (P ++ y :: R) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rcases hP with hP | ⟨hlen, it, ft, rfl⟩
    · exact pc_append_flat hP (pc_cons hy hR.1)
    · exact pc_parmove hlen (fun f T d hd => by
        show d ∈ (y :: R).foldr (liveBefore f) T; exact hb f _ d hd) (pc_cons hy hR.1)
  · rcases List.mem_append.1 hz with hz | hz
    · rcases hP with hP | ⟨-, it, ft, rfl⟩
      · exact (hP z hz).2
      · simp only [List.mem_singleton] at hz; subst hz; simp [Plain, TwoOK, isSpillCode]
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hyp
      · exact hR.2 z hz

theorem good_flat {c : List XInstruction} (h : Flat c) : Good c :=
  ⟨pc_flat h, fun y hy => (h y hy).2⟩

theorem good_cons {y : XInstruction} {R : List XInstruction} (h1 : NotPM y) (h2 : Plain y)
    (h : Good R) : Good (y :: R) :=
  ⟨pc_cons h1 h.1, fun z hz => (List.mem_cons.1 hz).elim (fun h => h ▸ h2) (h.2 z)⟩

theorem good_append {a b : List XInstruction} (ha : Flat a) (hb : Good b) : Good (a ++ b) :=
  ⟨pc_append_flat ha hb.1, fun z hz => (List.mem_append.1 hz).elim (fun h => (ha z h).2) (hb.2 z)⟩

theorem good_nil : Good [] := ⟨fun c1 _ _ _ _ c2 h => by simp at h, fun _ h => by simp at h⟩

theorem ret_parallel_single (x y : Nat) : Ret (parallel [x] [y]) Flat := by
  unfold parallel
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte]
  exact ret_liftM fun _ h => flat_moveList h

theorem twoOK_of {o : X86.Op.operation} {l : List Nat} {r : Nat}
    (h : ¬(twoAddress o && l.head? != some r && l.tail.contains r) = true) : TwoOK (.op o l r) := by
  cases l with
  | nil => trivial
  | cons a l =>
      intro ht
      simp only [ht, List.head?_cons, List.tail_cons, Bool.true_and, Bool.and_eq_true, bne_iff_ne,
        ne_eq, Option.some.injEq, List.contains_iff_mem, not_and, Decidable.not_not] at h
      by_cases hr : a = r
      · exact .inl hr
      · exact .inr fun hm => hr (Classical.byContradiction fun hc => absurd (h hc) (by simpa using hm))

theorem pm_op {o : X86.Op.operation} {l : List Nat} {r : Nat} : NotPM (.op o l r) := fun _ _ _ _ h => (nomatch h)

theorem ret_makeBlock (cfg : Config.CompilerConfig) (sg : signature) (types : RTLtyping.regenv)
    (ranges : RangeState) (info : RangeInfo) (i : RTL.instruction) :
    Ret (makeBlock cfg sg types ranges info i) Good := by
  have hb : ∀ s, Good [XInstruction.branch s] :=
    fun s => good_cons (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode]) good_nil
  unfold makeBlock
  simp only
  split
  · split
    next => exact ret_pure (hb _)
    next =>
      exact Ret.bind (ret_moveList _ _) fun r hr => ret_pure (good_append hr (hb _))
    next =>
      split
      · exact Ret.bind (ret_any _) fun _ _ =>
            Ret.bind (ret_pure (P := fun p : List Nat × Nat => TwoOK (.op _ p.1 p.2))
              (fun _ => Or.inl rfl)) fun p hp =>
            Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _) fun r2 h2 =>
            ret_pure (by
              simp only [List.append_assoc, List.singleton_append]
              exact good_append h1 (good_cons pm_op ⟨hp, rfl⟩ (good_append h2 (hb _))))
      · rename_i hc
        exact Ret.bind (ret_pure (P := fun p : List Nat × Nat => TwoOK (.op _ p.1 p.2))
              (twoOK_of hc)) fun p hp =>
            Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _) fun r2 h2 =>
            ret_pure (by
              simp only [List.append_assoc, List.singleton_append]
              exact good_append h1 (good_cons pm_op ⟨hp, rfl⟩ (good_append h2 (hb _))))
    next => exact ret_pure (good_cons (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode]) (hb _))
    next => exact ret_pure (good_cons (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode]) (hb _))
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun _ _ =>
        Ret.bind (ret_parallel _ _) fun r1 h1 => Ret.bind (ret_parallel_single _ _) fun r2 h2 =>
          ret_pure (by
            simp only [List.append_assoc, List.singleton_append]
            exact good_parallel h1 (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode])
              (fun f T d hd => by simp [liveBefore, mem_addUses, hd]) (good_append h2 (hb _)))
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun r1 h1 =>
        ret_pure (good_parallel h1 (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode])
          (fun f T d hd => by simp [liveBefore, mem_setOfList, hd]) good_nil)
    next =>
      exact Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _) fun r2 h2 =>
        ret_pure (by
          simp only [List.append_assoc, List.singleton_append]
          exact good_append h1 (good_cons (fun _ _ _ _ h => (nomatch h))
            (by simp [Plain, TwoOK, isSpillCode]) (good_append h2 (hb _))))
    next => exact ret_pure (good_cons (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode]) good_nil)
    next => exact ret_pure (good_cons (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode]) good_nil)
    next => exact ret_pure (good_cons (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode]) good_nil)
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun r1 h1 =>
        ret_pure (good_parallel h1 (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode])
          (fun f T d hd => by simp [liveBefore, mem_setOfList, hd]) good_nil)
  · exact ret_throw _ _

/-- The shape facts of `buildXTL` that `liveReaders` uses. -/
theorem buildXTL_shape {cfg : Config.CompilerConfig} {src : RTL.function} {types : RTLtyping.regenv}
    {X : XFunction} (hX : buildXTL cfg src types = .ok X) (hcl : CfgClosed src) :
    (∀ (k : Nat) (b : XBlock), X.blocks[k]? = some b → k ≠ X.entry → Good b.instructions) ∧
    (∀ (k : Nat) (b : XBlock), X.blocks[k]? = some b →
      PC b.instructions.tail ∧ ∀ y ∈ b.instructions, Plain y) ∧
    (∀ (j : Nat) (bj : XBlock), X.blocks[j]? = some bj → X.entry ∉ bj.successors) := by
  obtain ⟨R, P, I, hsplit, hsize, hblk⟩ := EntryLiveRoots.buildXTL_blocks hX
  obtain ⟨R0, P0, I0, entry, locs, code0, hsplit0, hfind, hsize0, hentry, -, hlast, -, -, -, -, hshape,
    -⟩ := EntryBlockProof.buildXTL_entry hX
  rw [hsplit] at hsplit0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit0
  obtain ⟨rfl, rfl, rfl⟩ := hsplit0
  obtain ⟨e, hI, -, hsr⟩ := EntryLiveRoots.splitLiveRanges_unfold hsplit
  have hfacts := splitRanges_spec src types I (compactIndices I) e
  rw [hsr] at hfacts
  have hgood : ∀ k, k < I.size → ∀ b, X.blocks[k]? = some b → Good b.instructions := by
    intro k hk b hb
    obtain ⟨b', t, code, t', hb', -, hcode, -, -, -, hrun, -⟩ := hblk k hk
    rw [hb] at hb'; cases hb'
    rw [hcode]
    exact ret_makeBlock _ _ _ _ _ _ t code t' hrun
  have hentryB : Good code0.tail ∧ ∀ y ∈ code0, Plain y := by
    rcases hshape with ⟨-, rfl⟩ | ⟨x, y, -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
    · exact ⟨good_nil, by simp⟩
    · split
      · exact ⟨good_nil, by simp⟩
      · exact ⟨good_nil, by simp [Plain, TwoOK, isSpillCode]⟩
    · exact ⟨good_nil, by simp [Plain, TwoOK, isSpillCode]⟩
  refine ⟨fun k b hb hk => hgood k ?_ b hb, fun k b hb => ?_, fun j bj hbj => ?_⟩
  · have := (Array.getElem?_eq_some_iff.1 hb).1; omega
  · by_cases hk : k < I.size
    · have h := hgood k hk b hb
      refine ⟨?_, h.2⟩
      cases hc : b.instructions with
      | nil => exact good_nil.1
      | cons y c => rw [hc] at h; exact h.1.tail
    · have hk' : k = I.size := by have := (Array.getElem?_eq_some_iff.1 hb).1; omega
      subst hk'
      rw [hlast] at hb; cases hb
      have hb2 : Good [XInstruction.branch src.fn_entrypoint] :=
        good_cons (fun _ _ _ _ h => (nomatch h)) (by simp [Plain, TwoOK, isSpillCode]) good_nil
      refine ⟨?_, fun y hy => ?_⟩
      · cases code0 with
        | nil => exact good_nil.1
        | cons z c =>
            simp only [List.cons_append, List.tail_cons]
            rcases hshape with ⟨-, h⟩ | ⟨x, y, -, -, h⟩ | ⟨-, it, ft, h⟩
            · cases h
            · split at h
              · cases h
              · simp only [List.cons.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hb2.1
            · simp only [List.cons.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hb2.1
      · rcases List.mem_append.1 hy with hy | hy
        · exact hentryB.2 y hy
        · exact hb2.2 y hy
  · rw [hentry]
    intro hs
    by_cases hj : j < I.size
    · obtain ⟨b', -, -, -, hb', -, -, hbs, -⟩ := hblk j hj
      rw [hbj] at hb'; cases hb'
      rw [hbs] at hs
      have := successor_lt src hcl I hI R j hj (hfacts.facts j hj) _ hs
      omega
    · have hj' : j = I.size := by have := (Array.getElem?_eq_some_iff.1 hbj).1; omega
      subst hj'
      rw [hlast] at hbj; cases hbj
      simp only [List.mem_singleton] at hs
      have := List.findIdx?_eq_some_iff_findIdx_eq.1 hfind
      rw [Array.length_toList] at this
      omega

/-- **`LiveReaders` for a spill round of the dead-code-eliminated `buildXTL` output.** -/
theorem liveReaders_of_build {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness}
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    {F : XFunction} {spilled : IndexSet} {round n maxAge : Nat}
    (hins : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (fr : SpillChains.Frame (eliminateDeadCode initial L0).1 F spilled maxAge)
    {L : Liveness} (hL : analyzeLiveness F = .ok L) :
    SpillChains.LiveReaders (eliminateDeadCode initial L0).1 F L := by
  have hwt := RTLtyping.type_function_correct cfg source types htypes
  have hpred0 : PredWF initial := (Outcome.of_ok (buildXTL_spec cfg source types hwt) hinit).2.2.1
  obtain ⟨hgood, htail, hentry⟩ := buildXTL_shape hinit (cfgClosed_of_wt cfg source types hwt)
  refine liveReaders fr hL0 hpred0 (fun i b hb y hy => (htail i b hb).2 y hy |>.2)
    (fun i b hb y hy => (htail i b hb).2 y hy |>.1) (fun i b hb ⟨j, bj, hbj, hs⟩ => ?_)
    (fun i b hb => (htail i b hb).1) (MemberOrigin.origVars htypes hinit L0)
    (XTLFixed.insertSpills_ext hins) (sameCFG_insertSpills _ _ _ _ _ hins) hL
  refine (hgood i b hb fun h => hentry j bj hbj ?_).1
  rw [← h]; exact hs

end CompCert4Lean.Allocator.Complete.LiveReadersBuild
