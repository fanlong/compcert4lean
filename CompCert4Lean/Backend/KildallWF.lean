import CompCert4Lean.Backend.Kildall

/-!
# Fuel-free Kildall iteration

`Kildall.Dataflow_Solver.fixpoint_from` iterates `step` under the
`PrimIter.num_iterations` fuel budget and returns `none` when it runs out.
This module iterates the same `step` by well-founded recursion. Termination
comes from a caller-supplied *potential* on node values that strictly
decreases whenever `propagate_succ` changes a value (a lattice-height
argument), together with a size on worklists that `pick` strictly decreases.
The measure is lexicographic: total potential over all propagation targets,
then worklist size.

The potential only needs to decrease on values satisfying an invariant
`Inv` (closed under `bot`, `lub` and `transf`); the iteration carries a proof
that every stored value satisfies it. Proofs are erased at runtime, so the
executable code is exactly `Dataflow_Solver.step` iterated.

The resulting solver returns a result unconditionally and satisfies the same
solution property as `Backward_Dataflow_Solver.fixpoint_allnodes_solution`.
-/

namespace CompCert4Lean.Backend.KildallWF

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Kildall
open CompCert4Lean.Backend.Kildall.Dataflow_Solver

/-- A potential on optional node values, strictly decreasing whenever
`propagate_succ` stores a new value obtained from `transf`, for values
satisfying the invariant `Inv`. -/
structure Potential (LAT : SemiLattice) (transf : positive → LAT.t → LAT.t) where
  Inv : LAT.t → Prop
  inv_bot : Inv LAT.bot
  inv_lub : ∀ x y, Inv x → Inv y → Inv (LAT.lub x y)
  inv_transf : ∀ n x, Inv x → Inv (transf n x)
  pot : Option LAT.t → Nat
  fresh : ∀ n x, Inv x → pot (some (transf n x)) < pot none
  grow : ∀ n x old, Inv x → Inv old →
    LAT.beq old (LAT.lub old (transf n x)) = false →
    pot (some (LAT.lub old (transf n x))) < pot (some old)

/-- A worklist size that `pick` strictly decreases. -/
structure NodeSetSize (NS : NodeSetOps) where
  size : NS.t → Nat
  pick_lt : ∀ s n s', NS.pick s = some (n, s') → size s' < size s

/-- Every stored value satisfies `Q`. -/
def ValuesSat {LAT : SemiLattice} {NS : NodeSetOps} (Q : LAT.t → Prop)
    (s : state LAT NS) : Prop :=
  ∀ n v, PTree.get n s.aval = some v → Q v

private theorem getSet {X : Type} (k n : positive) (v : X) (m : PTreeT X) :
    PTree.get k (PTree.set n v m) = if k = n then some v else PTree.get k m := by
  have := PTree.getSet_equation k n v (m : PTree.tree X)
  by_cases hk : k = n <;> simp_all

theorem abstr_value_sat {LAT : SemiLattice} {NS : NodeSetOps} (Q : LAT.t → Prop)
    (hbot : Q LAT.bot) (s : state LAT NS) (hs : ValuesSat Q s) (n : positive) :
    Q (abstr_value n s) := by
  unfold abstr_value
  cases h : PTree.get n s.aval with
  | none => exact hbot
  | some v => exact hs n v h

theorem propagate_succ_sat {LAT : SemiLattice} {NS : NodeSetOps}
    (Q : LAT.t → Prop) (hlub : ∀ x y, Q x → Q y → Q (LAT.lub x y))
    (s : state LAT NS) (out : LAT.t) (hout : Q out) (n : positive)
    (hs : ValuesSat Q s) : ValuesSat Q (propagate_succ s out n) := by
  unfold propagate_succ
  cases hget : PTree.get n s.aval with
  | none =>
      intro k v hk
      simp only [getSet] at hk
      by_cases hkn : k = n
      · simp [hkn] at hk; subst hk; exact hout
      · simp [hkn] at hk; exact hs k v hk
  | some old =>
      simp only
      split
      · exact hs
      · intro k v hk
        simp only [getSet] at hk
        by_cases hkn : k = n
        · simp [hkn] at hk; subst hk; exact hlub _ _ (hs n old hget) hout
        · simp [hkn] at hk; exact hs k v hk

theorem propagate_succ_list_sat {LAT : SemiLattice} {NS : NodeSetOps}
    (Q : LAT.t → Prop) (hlub : ∀ x y, Q x → Q y → Q (LAT.lub x y))
    (out : LAT.t) (hout : Q out) :
    ∀ (l : List positive) (s : state LAT NS), ValuesSat Q s →
      ValuesSat Q (propagate_succ_list s out l) := by
  intro l
  induction l with
  | nil => intro s hs; exact hs
  | cons n rem ih =>
      intro s hs
      exact ih _ (propagate_succ_sat Q hlub s out hout n hs)

theorem step_sat {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t)
    (Q : LAT.t → Prop) (hbot : Q LAT.bot) (hlub : ∀ x y, Q x → Q y → Q (LAT.lub x y))
    (htransf : ∀ n x, Q x → Q (transf n x)) (s s' : state LAT NS)
    (hstep : step code successors transf s = Sum.inr s') (hs : ValuesSat Q s) :
    ValuesSat Q s' := by
  unfold step at hstep
  cases hpick : NS.pick s.worklist with
  | none => simp [hpick] at hstep
  | some pair =>
      obtain ⟨pc, rem⟩ := pair
      cases hcode : PTree.get pc code with
      | none =>
          simp only [hpick, hcode, Sum.inr.injEq] at hstep
          subst hstep
          exact hs
      | some instr =>
          simp only [hpick, hcode, Sum.inr.injEq] at hstep
          subst hstep
          exact propagate_succ_list_sat Q hlub _
            (htransf _ _ (abstr_value_sat Q hbot s hs pc)) _
            { aval := s.aval, worklist := rem, visited := s.visited } hs

theorem steps_sat {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t)
    (Q : LAT.t → Prop) (hbot : Q LAT.bot) (hlub : ∀ x y, Q x → Q y → Q (LAT.lub x y))
    (htransf : ∀ n x, Q x → Q (transf n x)) (s1 s2 : state LAT NS)
    (hsteps : steps code successors transf s1 s2) (h1 : ValuesSat Q s1) :
    ValuesSat Q s2 := by
  induction hsteps with
  | steps_base => exact h1
  | steps_right s2 s3 _ hstep ih =>
      exact step_sat code successors transf Q hbot hlub htransf s2 s3 hstep ih

/-- Every node `propagate_succ` can touch: all successors listed in `code`. -/
def targets {A : Type} (code : PTreeT A) (successors : A → List positive) :
    List positive :=
  (PTree.elements code).flatMap (fun p => successors p.2)

def total {LAT : SemiLattice} {NS : NodeSetOps} {transf : positive → LAT.t → LAT.t}
    (P : Potential LAT transf) (K : List positive) (s : state LAT NS) : Nat :=
  (K.map (fun n => P.pot (PTree.get n s.aval))).sum

private theorem sum_le_of_le {K : List positive} {f g : positive → Nat}
    (h : ∀ k, g k ≤ f k) : (K.map g).sum ≤ (K.map f).sum := by
  induction K with
  | nil => simp
  | cons k K ih => simp only [List.map_cons, List.sum_cons]; have := h k; omega

private theorem sum_lt_of_le_of_lt {K : List positive} {f g : positive → Nat} {n : positive}
    (h : ∀ k, g k ≤ f k) (hn : g n < f n) (hmem : n ∈ K) :
    (K.map g).sum < (K.map f).sum := by
  induction K with
  | nil => simp at hmem
  | cons k K ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with hk | hK
      · subst hk
        have := sum_le_of_le (K := K) h
        omega
      · have := ih hK
        have := h k
        omega

private theorem total_set_lt {LAT : SemiLattice} {NS : NodeSetOps}
    {transf : positive → LAT.t → LAT.t} (P : Potential LAT transf)
    (K : List positive) (s : state LAT NS) (n : positive) (v : LAT.t)
    (w : NS.t) (vis : positive → Prop) (hmem : n ∈ K)
    (hlt : P.pot (some v) < P.pot (PTree.get n s.aval)) :
    total P K ({ aval := PTree.set n v s.aval, worklist := w, visited := vis } : state LAT NS)
      < total P K s := by
  unfold total
  apply sum_lt_of_le_of_lt (n := n) _ _ hmem
  · intro k
    dsimp only
    rw [getSet k]
    by_cases hk : k = n
    · subst hk; simp; omega
    · simp [hk]
  · dsimp only
    rw [getSet n]
    simpa using hlt

/-- One `propagate_succ` either leaves the state unchanged or strictly
decreases the total potential. -/
theorem propagate_succ_decrease {LAT : SemiLattice} {NS : NodeSetOps}
    {transf : positive → LAT.t → LAT.t} (P : Potential LAT transf)
    (K : List positive) (s : state LAT NS) (hs : ValuesSat P.Inv s)
    (m : positive) (x : LAT.t) (hx : P.Inv x) (n : positive) (hmem : n ∈ K) :
    propagate_succ s (transf m x) n = s ∨
      total P K (propagate_succ s (transf m x) n) < total P K s := by
  unfold propagate_succ
  cases hget : PTree.get n s.aval with
  | none =>
      right
      exact total_set_lt P K s n _ _ _ hmem (by rw [hget]; exact P.fresh m x hx)
  | some old =>
      simp only
      cases hbeq : LAT.beq old (LAT.lub old (transf m x)) with
      | true => left; simp
      | false =>
          right
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact total_set_lt P K s n _ _ _ hmem
            (by rw [hget]; exact P.grow m x old hx (hs n old hget) hbeq)

theorem propagate_succ_list_decrease {LAT : SemiLattice} {NS : NodeSetOps}
    {transf : positive → LAT.t → LAT.t} (P : Potential LAT transf)
    (K : List positive) (m : positive) (x : LAT.t) (hx : P.Inv x) :
    ∀ (l : List positive) (s : state LAT NS), ValuesSat P.Inv s → (∀ n ∈ l, n ∈ K) →
      propagate_succ_list s (transf m x) l = s ∨
        total P K (propagate_succ_list s (transf m x) l) < total P K s := by
  intro l
  induction l with
  | nil => intro s _ _; left; rfl
  | cons n rem ih =>
      intro s hs hK
      simp only [propagate_succ_list]
      have h1 := propagate_succ_decrease P K s hs m x hx n (hK n (by simp))
      have h2 := ih (propagate_succ s (transf m x) n)
        (propagate_succ_sat P.Inv P.inv_lub s _ (P.inv_transf m x hx) n hs)
        (fun k hk => hK k (by simp [hk]))
      rcases h1 with h1 | h1
      · rw [h1] at h2 ⊢; exact h2
      · right
        rcases h2 with h2 | h2
        · rw [h2]; exact h1
        · omega

private theorem successors_mem_targets {A : Type} (code : PTreeT A)
    (successors : A → List positive) (pc : positive) (instr : A)
    (hcode : PTree.get pc code = some instr) :
    ∀ n ∈ successors instr, n ∈ targets code successors := by
  intro n hn
  unfold targets
  exact List.mem_flatMap.mpr
    ⟨(pc, instr), PTree.elements_correct_proof code pc hcode, hn⟩

/-- Lexicographic measure: (total potential, worklist size). -/
def measure {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    {transf : positive → LAT.t → LAT.t} (code : PTreeT A)
    (successors : A → List positive) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (s : state LAT NS) : Nat × Nat :=
  (total P (targets code successors) s, Z.size s.worklist)

theorem step_decrease {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (s s' : state LAT NS) (hs : ValuesSat P.Inv s)
    (h : step code successors transf s = Sum.inr s') :
    Prod.Lex (· < ·) (· < ·) (measure code successors P Z s')
      (measure code successors P Z s) := by
  unfold step at h
  cases hpick : NS.pick s.worklist with
  | none => simp [hpick] at h
  | some pair =>
      obtain ⟨pc, rem⟩ := pair
      have hsize := Z.pick_lt _ _ _ hpick
      cases hcode : PTree.get pc code with
      | none =>
          simp only [hpick, hcode, Sum.inr.injEq] at h
          subst h
          exact Prod.Lex.right _ hsize
      | some instr =>
          simp only [hpick, hcode, Sum.inr.injEq] at h
          subst h
          rcases propagate_succ_list_decrease P (targets code successors) pc
              (abstr_value pc s) (abstr_value_sat P.Inv P.inv_bot s hs pc) (successors instr)
              { aval := s.aval, worklist := rem, visited := s.visited } hs
              (successors_mem_targets code successors pc instr hcode) with heq | hlt
          · unfold measure
            rw [heq]
            exact Prod.Lex.right _ hsize
          · unfold measure
            exact Prod.Lex.left _ _ (by simpa [total] using hlt)

/-- Fuel-free iteration of `Dataflow_Solver.step`. The invariant proof is
erased at runtime. -/
def iterate {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (s : state LAT NS) (hs : ValuesSat P.Inv s) : PMapT LAT.t :=
  match h : step code successors transf s with
  | .inl r => r
  | .inr s' => iterate code successors transf P Z s'
      (step_sat code successors transf P.Inv P.inv_bot P.inv_lub P.inv_transf s s' h hs)
termination_by measure code successors P Z s
decreasing_by exact step_decrease code successors transf P Z s s' hs h

theorem iterate_inl {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (s : state LAT NS) (hs : ValuesSat P.Inv s) (r : PMapT LAT.t)
    (h : step code successors transf s = Sum.inl r) :
    iterate code successors transf P Z s hs = r := by
  rw [iterate]
  split
  · next r' h' => rw [h] at h'; exact (Sum.inl.inj h').symm
  · next s' h' => rw [h] at h'; cases h'

theorem iterate_inr {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (s s' : state LAT NS) (hs : ValuesSat P.Inv s)
    (h : step code successors transf s = Sum.inr s') :
    iterate code successors transf P Z s hs = iterate code successors transf P Z s'
      (step_sat code successors transf P.Inv P.inv_bot P.inv_lub P.inv_transf s s' h hs) := by
  rw [iterate]
  split
  · next r' h' => rw [h] at h'; cases h'
  · next s'' h' => rw [h] at h'; cases h'; rfl

theorem iterate_charact {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (start s : state LAT NS) (hs : ValuesSat P.Inv s)
    (hsteps : steps code successors transf start s) :
    ∃ st, steps code successors transf start st ∧
      NS.pick st.worklist = none ∧
      iterate code successors transf P Z s hs = (LAT.bot, st.aval) :=
  match hstep : step code successors transf s with
  | .inl r => by
      rw [iterate_inl code successors transf P Z s hs r hstep]
      have hstep' := hstep
      unfold step at hstep'
      cases hpick : NS.pick s.worklist with
      | none =>
          simp only [hpick] at hstep'
          exact ⟨s, hsteps, hpick, (Sum.inl.inj hstep').symm⟩
      | some pair =>
          obtain ⟨pc, rem⟩ := pair
          cases hcode : PTree.get pc code <;> simp [hpick, hcode] at hstep'
  | .inr s' => by
      rw [iterate_inr code successors transf P Z s s' hs hstep]
      exact iterate_charact code successors transf P Z start s' _
        (steps_right start s s' hsteps hstep)
termination_by measure code successors P Z s
decreasing_by exact step_decrease code successors transf P Z s s' hs hstep

theorem start_state_allnodes_sat {A : Type} {LAT : SemiLattice} (NS : NodeSetOps)
    (code : PTreeT A) (Q : LAT.t → Prop) :
    ValuesSat Q (start_state_allnodes (LAT := LAT) NS code) := by
  intro k v hk
  simp only [start_state_allnodes] at hk
  rw [PTree.gempty] at hk
  cases hk

/-- Fuel-free counterpart of `Dataflow_Solver.fixpoint_allnodes`. -/
def fixpoint_allnodes {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) : PMapT LAT.t :=
  iterate code successors transf P Z (start_state_allnodes NS code)
    (start_state_allnodes_sat NS code P.Inv)

theorem fixpoint_allnodes_solution {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (LATlaws : SemiLatticeLaws LAT) (NSlaws : NodeSetLaws NS)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (n : positive) (instr : A) (s : positive)
    (hcode : PTree.get n code = some instr) (hsucc : s ∈ successors instr) :
    LAT.ge (PMap.get s (fixpoint_allnodes LAT NS code successors transf P Z))
      (transf n (PMap.get n (fixpoint_allnodes LAT NS code successors transf P Z))) := by
  rcases iterate_charact code successors transf P Z
      (start_state_allnodes NS code) (start_state_allnodes NS code) _
      (steps_base _) with ⟨st, hsteps, hpick, hres⟩
  unfold fixpoint_allnodes
  rw [hres]
  exact allnodes_final_solution LATlaws NSlaws code successors transf st
    hsteps hpick n instr s hcode hsucc

/-- Every value in the result satisfies any predicate that holds of `bot`,
is closed under `lub`, and is preserved by `transf`. -/
theorem fixpoint_allnodes_invariant {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (Q : LAT.t → Prop) (hbot : Q LAT.bot)
    (hlub : ∀ x y, Q x → Q y → Q (LAT.lub x y))
    (htransf : ∀ n x, Q x → Q (transf n x)) (n : positive) :
    Q (PMap.get n (fixpoint_allnodes LAT NS code successors transf P Z)) := by
  rcases iterate_charact code successors transf P Z
      (start_state_allnodes NS code) (start_state_allnodes NS code) _
      (steps_base _) with ⟨st, hsteps, _, hres⟩
  unfold fixpoint_allnodes
  rw [hres]
  have hsat := steps_sat code successors transf Q hbot hlub htransf _ st hsteps
    (start_state_allnodes_sat NS code Q)
  unfold PMap.get
  dsimp
  cases hN : PTree.get n st.aval with
  | none => exact hbot
  | some v => exact hsat n v hN

namespace Backward

/-- Backward counterpart of `KildallWF.fixpoint_allnodes_invariant`. -/
theorem fixpoint_allnodes_invariant' {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (Q : LAT.t → Prop) (hbot : Q LAT.bot)
    (hlub : ∀ x y, Q x → Q y → Q (LAT.lub x y))
    (htransf : ∀ n x, Q x → Q (transf n x)) (n : positive) :
    Q (PMap.get n (KildallWF.fixpoint_allnodes LAT NS
      (make_predecessors code successors) (fun l => l) transf P Z)) :=
  KildallWF.fixpoint_allnodes_invariant LAT NS _ _ transf P Z Q hbot hlub htransf n

/-- Fuel-free counterpart of `Backward_Dataflow_Solver.fixpoint_allnodes`. -/
def fixpoint_allnodes {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) : PMapT LAT.t :=
  KildallWF.fixpoint_allnodes LAT NS
    (make_predecessors code successors) (fun l => l)
    transf P Z

/-- Same solution property as
`Backward_Dataflow_Solver.fixpoint_allnodes_solution`, without the `some`
hypothesis: the fuel-free solver always produces a result. -/
theorem fixpoint_allnodes_solution {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (LATlaws : SemiLatticeLaws LAT) (NSlaws : NodeSetLaws NS)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (n : positive) (instr : A) (s : positive)
    (hcode : PTree.get n code = some instr) (hsucc : s ∈ successors instr) :
    LAT.ge (PMap.get n (fixpoint_allnodes LAT NS code successors transf P Z))
      (transf s (PMap.get s (fixpoint_allnodes LAT NS code successors transf P Z))) := by
  rcases make_predecessors_correct_2 code successors n instr s
      hcode hsucc with ⟨l, hpred, hn⟩
  exact KildallWF.fixpoint_allnodes_solution LAT NS LATlaws NSlaws
    (make_predecessors code successors) (fun l => l)
    transf P Z s l n hpred hn

end Backward

namespace HeapSize

open CompCert4Lean.Lib.Heaps

def nodes {E : OrderedType} : SplayHeapSet.R.heap E → Nat
  | .Empty => 0
  | .Node l _ r => nodes l + 1 + nodes r

theorem nodes_deleteMin {E : OrderedType} :
    ∀ (h : SplayHeapSet.R.heap E) (x : E.t), SplayHeapSet.R.findMin E h = some x →
      nodes (SplayHeapSet.R.deleteMin E h) < nodes h
  | .Empty, _, hmin => by simp [SplayHeapSet.R.findMin] at hmin
  | .Node .Empty _ b, _, _ => by
      simp [SplayHeapSet.R.deleteMin, nodes]
  | .Node (.Node .Empty x b) y c, _, _ => by
      simp [SplayHeapSet.R.deleteMin, nodes]
  | .Node (.Node (.Node a1 z a2) x b) y c, m, hmin => by
      have ih := nodes_deleteMin (.Node a1 z a2) m (by
        simpa [SplayHeapSet.R.findMin] using hmin)
      simp only [SplayHeapSet.R.deleteMin, nodes] at ih ⊢
      omega

end HeapSize

/-- Worklist size for the backward node set (splay heap node count). -/
def nodeSetBackwardSize : NodeSetSize NodeSetBackward where
  size := fun s => HeapSize.nodes s.1
  pick_lt := by
    intro s n s' hpick
    change (match Lib.Heaps.PHeap.findMin s with
      | some n => some (n, Lib.Heaps.PHeap.deleteMin s)
      | none => none) = some (n, s') at hpick
    cases hmin : Lib.Heaps.PHeap.findMin s with
    | none => simp [hmin] at hpick
    | some m =>
        simp only [hmin, Option.some.injEq] at hpick
        cases hpick
        exact HeapSize.nodes_deleteMin s.1 _ hmin

/-! ## Node-indexed invariants

`fixpoint_allnodes_invariant` uses one predicate for every node. To compare
the result with a per-node annotation (for example an upper bound on the
equations a backward analysis may require at each node) the predicate must
depend on the node. -/

namespace Indexed

/-- Every stored value at node `n` satisfies `Q n`. -/
def ValuesSat {LAT : SemiLattice} {NS : NodeSetOps} (Q : positive → LAT.t → Prop)
    (s : state LAT NS) : Prop :=
  ∀ n v, PTree.get n s.aval = some v → Q n v

theorem abstr_value_sat {LAT : SemiLattice} {NS : NodeSetOps}
    (Q : positive → LAT.t → Prop) (hbot : ∀ n, Q n LAT.bot)
    (s : state LAT NS) (hs : ValuesSat Q s) (n : positive) :
    Q n (abstr_value n s) := by
  unfold abstr_value
  cases h : PTree.get n s.aval with
  | none => exact hbot n
  | some v => exact hs n v h

theorem propagate_succ_sat {LAT : SemiLattice} {NS : NodeSetOps}
    (Q : positive → LAT.t → Prop)
    (hlub : ∀ n x y, Q n x → Q n y → Q n (LAT.lub x y))
    (s : state LAT NS) (out : LAT.t) (n : positive) (hout : Q n out)
    (hs : ValuesSat Q s) : ValuesSat Q (propagate_succ s out n) := by
  unfold propagate_succ
  cases hget : PTree.get n s.aval with
  | none =>
      intro k v hk
      simp only [getSet] at hk
      by_cases hkn : k = n
      · simp [hkn] at hk; subst hk; subst hkn; exact hout
      · simp [hkn] at hk; exact hs k v hk
  | some old =>
      simp only
      split
      · exact hs
      · intro k v hk
        simp only [getSet] at hk
        by_cases hkn : k = n
        · simp [hkn] at hk; subst hk; subst hkn
          exact hlub _ _ _ (hs _ old hget) hout
        · simp [hkn] at hk; exact hs k v hk

theorem propagate_succ_list_sat {LAT : SemiLattice} {NS : NodeSetOps}
    (Q : positive → LAT.t → Prop)
    (hlub : ∀ n x y, Q n x → Q n y → Q n (LAT.lub x y)) (out : LAT.t) :
    ∀ (l : List positive), (∀ n ∈ l, Q n out) → ∀ (s : state LAT NS),
      ValuesSat Q s → ValuesSat Q (propagate_succ_list s out l) := by
  intro l
  induction l with
  | nil => intro _ s hs; exact hs
  | cons n rem ih =>
      intro hout s hs
      exact ih (fun m hm => hout m (List.mem_cons_of_mem _ hm)) _
        (propagate_succ_sat Q hlub s out n (hout n (List.mem_cons_self ..)) hs)

theorem step_sat {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (Q : positive → LAT.t → Prop)
    (hbot : ∀ n, Q n LAT.bot) (hlub : ∀ n x y, Q n x → Q n y → Q n (LAT.lub x y))
    (htransf : ∀ pc instr n x, PTree.get pc code = some instr →
      n ∈ successors instr → Q pc x → Q n (transf pc x))
    (s s' : state LAT NS) (hstep : step code successors transf s = Sum.inr s')
    (hs : ValuesSat Q s) : ValuesSat Q s' := by
  unfold step at hstep
  cases hpick : NS.pick s.worklist with
  | none => simp [hpick] at hstep
  | some pair =>
      obtain ⟨pc, rem⟩ := pair
      cases hcode : PTree.get pc code with
      | none =>
          simp only [hpick, hcode, Sum.inr.injEq] at hstep
          subst hstep
          exact hs
      | some instr =>
          simp only [hpick, hcode, Sum.inr.injEq] at hstep
          subst hstep
          exact propagate_succ_list_sat Q hlub _ _
            (fun n hn => htransf pc instr n _ hcode hn (abstr_value_sat Q hbot s hs pc))
            { aval := s.aval, worklist := rem, visited := s.visited } hs

theorem steps_sat {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (Q : positive → LAT.t → Prop)
    (hbot : ∀ n, Q n LAT.bot) (hlub : ∀ n x y, Q n x → Q n y → Q n (LAT.lub x y))
    (htransf : ∀ pc instr n x, PTree.get pc code = some instr →
      n ∈ successors instr → Q pc x → Q n (transf pc x))
    (s1 s2 : state LAT NS) (hsteps : steps code successors transf s1 s2)
    (h1 : ValuesSat Q s1) : ValuesSat Q s2 := by
  induction hsteps with
  | steps_base => exact h1
  | steps_right s2 s3 _ hstep ih =>
      exact step_sat code successors transf Q hbot hlub htransf s2 s3 hstep ih

/-- Node-indexed invariant of the fuel-free solver: if `Q n` holds of `bot`,
is closed under `lub`, and propagation from `pc` to a successor `n` maps
`Q pc` into `Q n`, then the result at every node `n` satisfies `Q n`. -/
theorem fixpoint_allnodes_invariant {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (Q : positive → LAT.t → Prop) (hbot : ∀ n, Q n LAT.bot)
    (hlub : ∀ n x y, Q n x → Q n y → Q n (LAT.lub x y))
    (htransf : ∀ pc instr n x, PTree.get pc code = some instr →
      n ∈ successors instr → Q pc x → Q n (transf pc x)) (n : positive) :
    Q n (PMap.get n (KildallWF.fixpoint_allnodes LAT NS code successors transf P Z)) := by
  rcases iterate_charact code successors transf P Z
      (start_state_allnodes NS code) (start_state_allnodes NS code) _
      (steps_base _) with ⟨st, hsteps, _, hres⟩
  unfold KildallWF.fixpoint_allnodes
  rw [hres]
  have hsat := steps_sat code successors transf Q hbot hlub htransf _ st hsteps
    (by
      intro k v hk
      simp only [start_state_allnodes] at hk
      rw [PTree.gempty] at hk
      cases hk)
  unfold PMap.get
  dsimp
  cases hN : PTree.get n st.aval with
  | none => exact hbot n
  | some v => exact hsat n v hN

/-- Converse of `add_successors_correct`. -/
theorem add_successors_complete :
    ∀ (tolist : List positive) (src : positive) (pred : PTreeT (List positive))
      (n s : positive), n ∈ successors_list (add_successors pred src tolist) s →
      n ∈ successors_list pred s ∨ (n = src ∧ s ∈ tolist) := by
  intro tolist src
  induction tolist with
  | nil => intro pred n s h; exact Or.inl (by simpa [add_successors] using h)
  | cons to rem ih =>
      intro pred n s h
      simp only [add_successors] at h
      rcases ih _ n s h with h | ⟨hn, hs⟩
      · unfold successors_list at h
        rw [PTree.gsspec_proof] at h
        cases hpeq : CompCert4Lean.Lib.Coqlib.peq s to with
        | left heq =>
            rw [hpeq] at h
            subst s
            simp only [List.mem_cons] at h
            rcases h with h | h
            · exact Or.inr ⟨h, List.mem_cons_self ..⟩
            · exact Or.inl (by unfold successors_list; exact h)
        | right hne =>
            rw [hpeq] at h
            exact Or.inl (by unfold successors_list; exact h)
      · exact Or.inr ⟨hn, List.mem_cons_of_mem _ hs⟩

/-- Converse of `make_predecessors_correct_1`: every recorded predecessor is
a real predecessor. -/
theorem make_predecessors_complete {A : Type} (code : PTreeT A)
    (successors : A → List positive) (s : positive) (l : List positive) (n : positive)
    (hl : PTree.get s (make_predecessors code successors) = some l) (hn : n ∈ l) :
    ∃ instr, PTree.get n code = some instr ∧ s ∈ successors instr := by
  let P : PTreeT A → PTreeT (List positive) → Prop := fun m pred =>
    ∀ n s, n ∈ successors_list pred s →
      ∃ instr, PTree.get n m = some instr ∧ s ∈ successors instr
  have hfold : P code
      (PTree.fold (fun pred pc instr => add_successors pred pc (successors instr))
        code (PTree.empty (List positive))) := by
    apply PTree_Properties.fold_rec_proof
    · intro m m' pred hext hP n s hmem
      rcases hP n s hmem with ⟨i, hi, hs⟩
      exact ⟨i, (hext n) ▸ hi, hs⟩
    · intro n s hmem
      simp [successors_list, PTree.empty, PTree.get] at hmem
    · intro m pred k v hnone _ hP n s hmem
      rcases add_successors_complete _ _ _ n s hmem with hmem | ⟨hnk, hs⟩
      · rcases hP n s hmem with ⟨i, hi, hs⟩
        refine ⟨i, ?_, hs⟩
        rw [PTree.getSet_equation]
        split
        · next h => subst h; rw [hnone] at hi; cases hi
        · exact hi
      · subst hnk
        refine ⟨v, ?_, hs⟩
        rw [PTree.getSet_equation]
        simp
  have := hfold n s
  unfold make_predecessors at hl
  exact this (by unfold successors_list; rw [hl]; exact hn)

/-- Node-indexed invariant for the backward solver, stated on the original
control-flow graph: propagation along an edge `n → s` (that is, from `s` to its
predecessor `n`) maps `Q s` into `Q n`. -/
theorem backward_invariant {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (Q : positive → LAT.t → Prop) (hbot : ∀ n, Q n LAT.bot)
    (hlub : ∀ n x y, Q n x → Q n y → Q n (LAT.lub x y))
    (htransf : ∀ n instr s x, PTree.get n code = some instr →
      s ∈ successors instr → Q s x → Q n (transf s x)) (n : positive) :
    Q n (PMap.get n (Backward.fixpoint_allnodes LAT NS code successors transf P Z)) := by
  unfold Backward.fixpoint_allnodes
  apply fixpoint_allnodes_invariant LAT NS _ _ transf P Z Q hbot hlub _ n
  intro pc l m x hl hm hx
  rcases make_predecessors_complete code successors pc l m hl hm with ⟨instr, hi, hs⟩
  exact htransf m instr pc x hi hs hx

end Indexed


/-! ## Single-entry iteration

Fuel-free counterpart of `Dataflow_Solver.fixpoint`, which starts from
`start_state enode eval`. When the fuel-capped solver returns a result, the
fuel-free one returns the same result (`fixpoint_eq`). -/

/-- Every state satisfying `R` either finishes with a result satisfying `Q`
or steps to a state satisfying `R`; then the iteration's result satisfies
`Q`. -/
theorem iterate_prop {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (R : state LAT NS → Prop) (Q : PMapT LAT.t → Prop)
    (hstep : ∀ s, R s → match step code successors transf s with
      | .inl r => Q r
      | .inr s' => R s')
    (s : state LAT NS) (hs : ValuesSat P.Inv s) (hR : R s) :
    Q (iterate code successors transf P Z s hs) :=
  match h : step code successors transf s with
  | .inl r => by
      rw [iterate_inl code successors transf P Z s hs r h]
      have := hstep s hR
      rw [h] at this
      exact this
  | .inr s' => by
      rw [iterate_inr code successors transf P Z s s' hs h]
      have := hstep s hR
      rw [h] at this
      exact iterate_prop code successors transf P Z R Q hstep s' _ this
termination_by measure code successors P Z s
decreasing_by exact step_decrease code successors transf P Z s s' hs h

/-- When the fuel-capped iteration returns a result, the fuel-free iteration
returns the same result. -/
theorem iterate_eq_of_fixpoint_from {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (start : state LAT NS) (hs : ValuesSat P.Inv start)
    (r : PMapT LAT.t) (h : fixpoint_from code successors transf start = some r) :
    iterate code successors transf P Z start hs = r := by
  have hprop := CompCert4Lean.Lib.Iteration.PrimIter.iterate_prop
    (state LAT NS) (PMapT LAT.t) (step code successors transf)
    (fun st => ∃ hst : ValuesSat P.Inv st,
      iterate code successors transf P Z st hst = iterate code successors transf P Z start hs)
    (fun r => iterate code successors transf P Z start hs = r)
    (by
      intro st ⟨hst, heq⟩
      cases hstep : step code successors transf st with
      | inl r' =>
          dsimp only
          rw [← heq, iterate_inl code successors transf P Z st hst r' hstep]
      | inr st' =>
          dsimp only
          refine ⟨step_sat code successors transf P.Inv P.inv_bot P.inv_lub P.inv_transf
            st st' hstep hst, ?_⟩
          rw [← heq, iterate_inr code successors transf P Z st st' hst hstep])
  exact hprop start r h ⟨hs, rfl⟩

theorem start_state_sat {LAT : SemiLattice} {NS : NodeSetOps} (Q : LAT.t → Prop)
    (enode : positive) (eval : LAT.t) (h : Q eval) :
    ValuesSat Q (@start_state LAT NS enode eval) := by
  intro k v hk
  simp only [start_state] at hk
  rw [getSet] at hk
  split at hk
  · cases hk; exact h
  · rw [PTree.gempty] at hk; cases hk

/-- Fuel-free counterpart of `Dataflow_Solver.fixpoint`. -/
def fixpoint {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (enode : positive) (eval : LAT.t) (heval : P.Inv eval) :
    PMapT LAT.t :=
  iterate code successors transf P Z (@start_state LAT NS enode eval)
    (start_state_sat P.Inv enode eval heval)

theorem fixpoint_eq {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (enode : positive) (eval : LAT.t) (heval : P.Inv eval)
    (r : PMapT LAT.t)
    (h : Dataflow_Solver.fixpoint LAT NS code successors transf enode eval = some r) :
    fixpoint LAT NS code successors transf P Z enode eval heval = r :=
  iterate_eq_of_fixpoint_from code successors transf P Z _ _ r h

/-- Same solution property as `Dataflow_Solver.fixpoint_solution`, without the
`some` premise. -/
theorem fixpoint_solution {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (LATlaws : SemiLatticeLaws LAT) (NSlaws : NodeSetLaws NS)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (enode : positive) (eval : LAT.t) (heval : P.Inv eval)
    (n : positive) (instr : A) (s : positive)
    (hcode : PTree.get n code = some instr) (hsucc : s ∈ successors instr)
    (hbot : ∀ n, LAT.eq (transf n LAT.bot) LAT.bot) :
    LAT.ge (PMap.get s (fixpoint LAT NS code successors transf P Z enode eval heval))
      (transf n (PMap.get n (fixpoint LAT NS code successors transf P Z enode eval heval))) := by
  rcases iterate_charact code successors transf P Z
      (@start_state LAT NS enode eval) _ _ (steps_base _) with ⟨st, hsteps, hpick, hres⟩
  unfold fixpoint
  rw [hres]
  have hgood := steps_state_good (LAT := LAT) (NS := NS)
    LATlaws NSlaws code successors transf
    (@start_state LAT NS enode eval) st hsteps
    (start_state_good (LAT := LAT) (NS := NS) LATlaws NSlaws
      code successors transf enode eval)
  rcases hgood with ⟨hstable, hdefined⟩
  unfold PMap.get
  dsimp
  cases hval : PTree.get n st.aval with
  | none =>
      apply LATlaws.ge_trans _ LAT.bot _
      · exact LATlaws.ge_bot _
      · exact LATlaws.ge_refl _ _ (LATlaws.eq_sym _ _ (hbot n))
  | some v =>
      have hv := hdefined n v hval
      rcases hstable n hv with hwork | hstable'
      · exact False.elim ((NSlaws.pick_none st.worklist n hpick) hwork)
      · have hs := hstable' instr s hcode hsucc
        change optge LAT (PTree.get s st.aval) (some (transf n (abstr_value n st))) at hs
        unfold abstr_value at hs
        rw [hval] at hs
        cases hS : PTree.get s st.aval with
        | none =>
            simp only [hS] at hs
            cases hs
        | some w =>
            simp only [hS] at hs
            cases hs with
            | optge_some h =>
                simpa [hS] using h

/-- Same entry property as `Dataflow_Solver.fixpoint_entry`, without the
`some` premise. -/
theorem fixpoint_entry {A : Type} (LAT : SemiLattice) (NS : NodeSetOps)
    (LATlaws : SemiLatticeLaws LAT) (NSlaws : NodeSetLaws NS)
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : Potential LAT transf)
    (Z : NodeSetSize NS) (enode : positive) (eval : LAT.t) (heval : P.Inv eval) :
    LAT.ge (PMap.get enode (fixpoint LAT NS code successors transf P Z enode eval heval))
      eval := by
  rcases iterate_charact code successors transf P Z
      (@start_state LAT NS enode eval) _ _ (steps_base _) with ⟨st, hsteps, _, hres⟩
  unfold fixpoint
  rw [hres]
  have hincr := steps_incr (LAT := LAT) (NS := NS)
    LATlaws NSlaws code successors transf enode
    (@start_state LAT NS enode eval) st hsteps
  rcases hincr with ⟨hge, _⟩
  have hstart : PTree.get enode
      (@start_state LAT NS enode eval).aval = some eval := by
    dsimp [start_state]
    simpa using (PTree.getSet_equation enode enode eval (PTree.empty LAT.t))
  rw [hstart] at hge
  cases hval : PTree.get enode st.aval with
  | none =>
      simp only [hval] at hge
      cases hge
  | some w =>
      rw [hval] at hge
      cases hge with
      | optge_some hgw =>
          unfold PMap.get
          dsimp
          simp only [hval]
          exact hgw

namespace HeapSize

open CompCert4Lean.Lib.Heaps

theorem nodes_deleteMax {E : OrderedType} :
    ∀ (h : SplayHeapSet.R.heap E) (x : E.t), SplayHeapSet.R.findMax E h = some x →
      nodes (SplayHeapSet.R.deleteMax E h) < nodes h
  | .Empty, _, hmax => by simp [SplayHeapSet.R.findMax] at hmax
  | .Node b _ .Empty, _, _ => by
      simp [SplayHeapSet.R.deleteMax, nodes]
  | .Node b x (.Node c y .Empty), _, _ => by
      simp [SplayHeapSet.R.deleteMax, nodes]
  | .Node a x (.Node b y (.Node c1 z c2)), m, hmax => by
      have ih := nodes_deleteMax (.Node c1 z c2) m (by
        simpa [SplayHeapSet.R.findMax] using hmax)
      simp only [SplayHeapSet.R.deleteMax, nodes] at ih ⊢
      omega

end HeapSize

/-- Worklist size for the forward node set (splay heap node count). -/
def nodeSetForwardSize : NodeSetSize NodeSetForward where
  size := fun s => HeapSize.nodes s.1
  pick_lt := by
    intro s n s' hpick
    change (match Lib.Heaps.PHeap.findMax s with
      | some n => some (n, Lib.Heaps.PHeap.deleteMax s)
      | none => none) = some (n, s') at hpick
    cases hmax : Lib.Heaps.PHeap.findMax s with
    | none => simp [hmax] at hpick
    | some m =>
        simp only [hmax, Option.some.injEq] at hpick
        cases hpick
        exact HeapSize.nodes_deleteMax s.1 _ hmax

end CompCert4Lean.Backend.KildallWF
