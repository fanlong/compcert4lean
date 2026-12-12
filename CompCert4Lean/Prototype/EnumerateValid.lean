import CompCert4Lean.Prototype.Services
import CompCert4Lean.Backend.Linearizeproof

/-!
# The prototype's block enumeration passes Linearize's validation

`Linearize.enumerate` validates the proposal of its enumeration oracle: no
node twice (`nodeset_of_list`), and every node of the code that `reachable`
marks present (`check_reachable`). The order is not checked. The prototype's
oracle is `Prototype.enumerateBlocks`, a traversal from the entry that lays
out chains of non-join branches as blocks.

`enumerateBlocks_valid` proves that its proposal passes whenever the Kildall
analysis behind `reachable` converges (`reachable_aux f ≠ none`):

* Kildall's result marks only nodes reachable from the entry
  (`reachable_aux_sound`), since its worklist propagates a `true` only from a
  node already marked;
* the traversal adds a node at most once (its `visited` set), and it is closed
  under successors: its fuel, one step per edge plus one, covers every node it
  pushes, because each laid-out block pushes at most the successors of its
  last node and each node ends at most one block (the potential `pot`).

If the analysis does not converge within its fuel (`PrimIter.num_iterations`,
10^12 steps), `reachable` marks every node, including nodes Tunneling has
bypassed, which the traversal never reaches; the validation then fails. That
fuel is the remaining resource limit.
-/

namespace CompCert4Lean.Prototype.EnumerateValid

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend
open CompCert4Lean.Lib.Maps

/-! ## Kildall marks only reachable nodes -/

theorem get_set_same {B : Type} (n : positive) (x : B) (m : PTree.t B) :
    PTree.get n (PTree.set n x m) = some x := PTree.gss n x m

theorem get_set_other {B : Type} {n n' : positive} (x : B) (m : PTree.t B) (h : n ≠ n') :
    PTree.get n (PTree.set n' x m) = PTree.get n m := PTree.gso x m h

section Kildall

open CompCert4Lean.Backend.Kildall
open CompCert4Lean.Backend.Kildall.Dataflow_Solver

variable {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
  (code : PTreeT A) (successors : A → List positive) (entry : positive)
  (T : LAT.t → Prop)

/-- Every value satisfying `T` sits at a node reachable from `entry`. -/
def Marked (s : state LAT NS) : Prop :=
  ∀ n v, PTree.get n s.aval = some v → T v → reachable code successors entry n

theorem propagate_succ_marked (hlub : ∀ a b, T (LAT.lub a b) → T a ∨ T b)
    (s : state LAT NS) (out : LAT.t) (m : positive) (hs : Marked code successors entry T s)
    (hout : T out → reachable code successors entry m) :
    Marked code successors entry T (propagate_succ s out m) := by
  intro n v hget hv
  unfold propagate_succ at hget
  split at hget
  · dsimp only at hget
    by_cases hnm : n = m
    · subst hnm
      rw [get_set_same] at hget
      cases hget
      exact hout hv
    · rw [get_set_other _ _ hnm] at hget
      exact hs n v hget hv
  · rename_i old hold
    dsimp only at hget
    split at hget
    · exact hs n v hget hv
    · dsimp only at hget
      by_cases hnm : n = m
      · subst hnm
        rw [get_set_same] at hget
        cases hget
        rcases hlub _ _ hv with h | h
        · exact hs _ _ hold h
        · exact hout h
      · rw [get_set_other _ _ hnm] at hget
        exact hs n v hget hv

theorem propagate_succ_list_marked (hlub : ∀ a b, T (LAT.lub a b) → T a ∨ T b)
    (out : LAT.t) :
    ∀ (l : List positive) (s : state LAT NS), Marked code successors entry T s →
      (∀ m ∈ l, T out → reachable code successors entry m) →
      Marked code successors entry T (propagate_succ_list s out l)
  | [], s, hs, _ => hs
  | m :: l, s, hs, hl => by
      simp only [propagate_succ_list]
      exact propagate_succ_list_marked hlub out l _
        (propagate_succ_marked code successors entry T hlub s out m hs (hl m (.head _)))
        (fun m' hm' => hl m' (.tail _ hm'))

/-- The fixpoint's result satisfies `T` only at reachable nodes, when the
transfer function is the identity. -/
theorem fixpoint_marked (hbot : ¬ T LAT.bot) (hlub : ∀ a b, T (LAT.lub a b) → T a ∨ T b)
    (eval : LAT.t) (rs : PMapT LAT.t)
    (h : fixpoint LAT NS code successors (fun _ v => v) entry eval = some rs) :
    ∀ n, T (PMap.get n rs) → reachable code successors entry n := by
  have hstart : Marked code successors entry T (@start_state LAT NS entry eval) := by
    intro n v hget _
    simp only [start_state] at hget
    by_cases hn : n = entry
    · subst hn; exact reachable.reachable_refl _
    · rw [get_set_other _ _ hn, PTree.gempty] at hget; cases hget
  refine CompCert4Lean.Lib.Iteration.PrimIter.iterate_prop _ _ _
    (Marked code successors entry T)
    (fun rs => ∀ n, T (PMap.get n rs) → reachable code successors entry n) ?_ _ rs h hstart
  intro s hs
  unfold step
  cases hpick : NS.pick s.worklist with
  | none =>
      dsimp only
      intro n hn
      simp only [PMap.get] at hn
      split at hn
      · exact hs _ _ ‹_› hn
      · exact absurd hn hbot
  | some p =>
      obtain ⟨n, rem⟩ := p
      dsimp only
      cases hinstr : PTree.get n code with
      | none => exact hs
      | some instr =>
          dsimp only
          apply propagate_succ_list_marked code successors entry T hlub
          · exact hs
          · intro m hm hout
            have hn : reachable code successors entry n := by
              simp only [abstr_value] at hout
              split at hout
              · exact absurd hout hbot
              · exact hs _ _ ‹_› hout
            exact reachable_right code successors entry n m instr hn hinstr hm

end Kildall

/-- `reachable_aux` marks only nodes reachable from the entry. -/
theorem reachable_aux_sound (f : LTL.function) (rs : PMap.t Bool)
    (h : Linearize.reachable_aux f = some rs) (n : positive)
    (hn : PMap.get n rs = true) :
    Kildall.reachable f.fn_code LTL.successors_block f.fn_entrypoint n := by
  unfold Linearize.reachable_aux at h
  have key := @fixpoint_marked LTL.bblock Linearize.DS.L Kildall.NodeSetForward f.fn_code
    LTL.successors_block f.fn_entrypoint (fun b => b = true) (fun hb => nomatch hb)
    (fun a b hab => by
      cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hab)
    true rs h
  exact key n hn

/-! ## Linearize's validation, converse direction -/

section Validation

open CompCert4Lean.Backend.Linearize

theorem nodeset_of_list_ok :
    ∀ (l : List positive) (s0 : Nodeset.t), l.Nodup → (∀ x ∈ l, ¬ Nodeset.In x s0) →
      ∃ s, nodeset_of_list l s0 = .OK s ∧ ∀ pc, Nodeset.In pc s ↔ Nodeset.In pc s0 ∨ pc ∈ l
  | [], s0, _, _ => ⟨s0, rfl, fun pc => ⟨Or.inl, fun h => h.elim id (fun h => nomatch h)⟩⟩
  | a :: l, s0, hnd, hout => by
      have ha : Nodeset.mem a s0 = false := by
        cases hm : Nodeset.mem a s0
        · rfl
        · exact absurd (Nodeset.mem_2_proof s0 a hm) (hout a (.head _))
      obtain ⟨hal, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨s, hs, hmem⟩ := nodeset_of_list_ok l (Nodeset.add a s0) hnd' (by
        intro x hx hin
        rcases (Linearizeproof.NodesetFacts.add_iff_proof (s := s0) a x).mp hin with h | h
        · cases h; exact hal hx
        · exact hout x (.tail _ hx) h)
      refine ⟨s, by simp only [nodeset_of_list, ha]; exact hs, fun pc => ?_⟩
      have hiff := Linearizeproof.NodesetFacts.add_iff_proof (s := s0) a pc
      rw [hmem pc]
      constructor
      · rintro (h | h)
        · rcases hiff.mp h with h | h
          · cases h; exact Or.inr (.head _)
          · exact Or.inl h
        · exact Or.inr (.tail _ h)
      · rintro (h | h)
        · exact Or.inl (hiff.mpr (Or.inr h))
        · cases h with
          | head => exact Or.inl (hiff.mpr (Or.inl rfl))
          | tail _ h => exact Or.inr h

theorem check_reachable_ok (f : LTL.function) (reach : PMap.t Bool) (s : Nodeset.t)
    (h : ∀ pc i, PTree.get pc f.fn_code = some i → PMap.get pc reach = true →
      Nodeset.In pc s) :
    check_reachable f reach s = true := by
  unfold check_reachable
  have hspec := PTree.fold_spec_proof (A := LTL.bblock) (B := Bool)
    (check_reachable_aux reach s) true f.fn_code
  refine hspec.trans ?_
  suffices ∀ (l : List (LTL.node × LTL.bblock)) (ok : Bool), ok = true →
      (∀ e ∈ l, PTree.get e.1 f.fn_code = some e.2) →
      List.foldl (fun a p => check_reachable_aux reach s a p.1 p.2) ok l = true from
    this _ true rfl (fun e he => PTree.elements_complete_proof f.fn_code e.1 e.2 he)
  intro l
  induction l with
  | nil => intro ok hok _; exact hok
  | cons e l ih =>
      intro ok hok hl
      simp only [List.foldl]
      apply ih _ _ (fun e' he' => hl e' (.tail _ he'))
      unfold check_reachable_aux
      split
      · rename_i hr
        have hm := CompCert4Lean.Lib.FSetAVLplus.Make.mem_1 s e.1 (h e.1 e.2 (hl e (.head _)) hr)
        change Nodeset.mem e.1 s = true at hm
        rw [hok, hm]
        rfl
      · exact hok

end Validation

/-! ## The traversal -/

section Traversal

open CompCert4Lean.Prototype (layoutBlock enumerateBlocks branchTarget)

variable (S : LTL.function)

local notation "key" => posToNat

/-- The successors the traversal sees at a node. -/
def succ (n : positive) : List positive :=
  LTL.successors_block ((PTree.get n S.fn_code).getD [])

/-- Successor counts of the code nodes not yet visited. -/
def pot (V : Std.HashSet Nat) : Nat :=
  ((PTree.elements S.fn_code).map fun e =>
    if V.contains (key e.1) then 0 else (LTL.successors_block e.2).length).sum

theorem key_inj {a b : positive} (h : key a = key b) : a = b :=
  posToNat_injective h

theorem contains_insert_iff (V : Std.HashSet Nat) (a y : Nat) :
    (V.insert a).contains y = true ↔ a = y ∨ V.contains y = true := by
  rw [Std.HashSet.contains_insert]; simp

theorem nodup_of_norepet {B : Type} {l : List B} (h : CompCert4Lean.Lib.Coqlib.list_norepet l) :
    l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hd hmem htail ih => exact List.nodup_cons.mpr ⟨hmem, ih⟩

theorem sum_map_zero {B : Type} (f : B → Nat) :
    ∀ (l : List B), (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.map_cons, List.sum_cons, h x (.head _), sum_map_zero f l
        (fun y hy => h y (.tail _ hy))]

/-- Visiting `k` removes its successors from the potential. -/
theorem pot_insert (V : Std.HashSet Nat) (k : positive) (hk : V.contains (key k) = false) :
    pot S (V.insert (key k)) + (succ S k).length = pot S V := by
  let F : positive × LTL.bblock → Nat := fun e =>
    if key e.1 = key k then (LTL.successors_block e.2).length else 0
  have hA : ∀ l : List (positive × LTL.bblock),
      (l.map fun e => if (V.insert (key k)).contains (key e.1) then 0
        else (LTL.successors_block e.2).length).sum + (l.map F).sum =
      (l.map fun e => if V.contains (key e.1) then 0
        else (LTL.successors_block e.2).length).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
        simp only [List.map_cons, List.sum_cons]
        have hc : (V.insert (key k)).contains (key e.1) = (decide (key k = key e.1) || V.contains (key e.1)) := by
          rw [Std.HashSet.contains_insert]
          rfl
        rw [hc]
        simp only [F] at ih ⊢
        by_cases he : key e.1 = key k
        · rw [he] at ⊢
          simp only [decide_true, Bool.true_or, ↓reduceIte, hk, Bool.false_eq_true]
          omega
        · have he' : ¬ key k = key e.1 := fun h => he h.symm
          simp only [he, he', decide_false, Bool.false_or, ↓reduceIte]
          omega
  have hB : ((PTree.elements S.fn_code).map F).sum = (succ S k).length := by
    have hkeys := nodup_of_norepet (PTree.elements_keys_norepet S.fn_code)
    have hcomp := fun e (he : e ∈ PTree.elements S.fn_code) =>
      PTree.elements_complete_proof S.fn_code e.1 e.2 he
    unfold succ
    cases hget : PTree.get k S.fn_code with
    | none =>
        simp only [Option.getD, LTL.successors_block]
        apply sum_map_zero
        intro e he
        simp only [F]
        split
        · rename_i hek; have := hcomp e he; rw [key_inj hek, hget] at this; cases this
        · rfl
    | some b =>
        simp only [Option.getD]
        have hin := PTree.elements_correct_proof S.fn_code k hget
        clear hget
        revert hkeys hcomp hin
        generalize PTree.elements S.fn_code = L
        intro hkeys hcomp hin
        induction L with
        | nil => cases hin
        | cons e l ih =>
            simp only [List.map_cons, List.sum_cons] at hkeys ⊢
            obtain ⟨hnot, hkeys'⟩ := List.nodup_cons.mp hkeys
            cases hin with
            | head =>
                have : (l.map F).sum = 0 := by
                  apply sum_map_zero
                  intro e' he'
                  simp only [F]
                  split
                  · rename_i h
                    exact absurd (List.mem_map.mpr ⟨e', he', key_inj h⟩) hnot
                  · rfl
                simp only [F, ↓reduceIte] at this ⊢
                rw [this, Nat.add_zero]
                rfl
            | tail _ hin' =>
                have hek : e.1 ≠ k := by
                  intro h; apply hnot; rw [h]; exact List.mem_map.mpr ⟨_, hin', rfl⟩
                have hek' : ¬ key e.1 = key k := fun h => hek (key_inj h)
                simp only [F, hek', ↓reduceIte, Nat.zero_add]
                exact ih hkeys' (fun e he => hcomp e (.tail _ he)) hin'
  unfold pot
  rw [← hB]
  exact hA _

theorem successors_of_branchTarget :
    ∀ (instrs : LTL.bblock) (t : positive), branchTarget instrs = some t →
      LTL.successors_block instrs = [t]
  | [], _, h => by cases h
  | i :: rest, t, h => by
      cases i <;> simp only [branchTarget] at h <;>
        first
        | (cases h; rfl)
        | cases h
        | (simp only [LTL.successors_block]; exact successors_of_branchTarget rest t h)

theorem layout_spec (J : Std.HashSet Nat) :
    ∀ (fuel : Nat) (node : positive) (V : Std.HashSet Nat) (block : List positive),
      (0 < fuel ∨ ∃ b rest, block = b :: rest ∧ succ S b = [node]) →
      ∃ new : List positive,
        (layoutBlock S J fuel node V block).1 = block.reverse ++ new ∧
        new.Nodup ∧
        (∀ x ∈ new, V.contains (key x) = false) ∧
        (∀ y, (layoutBlock S J fuel node V block).2.2.contains y = true ↔
          (V.contains y = true ∨ ∃ x ∈ new, key x = y)) ∧
        pot S (layoutBlock S J fuel node V block).2.2 + (new.map fun x => (succ S x).length).sum =
          pot S V ∧
        (layoutBlock S J fuel node V block).2.1.length ≤
          (new.map fun x => (succ S x).length).sum + (if block = [] then 0 else 1) ∧
        (∀ x ∈ new, ∀ y ∈ succ S x,
          y ∈ new ∨ V.contains (key y) = true ∨ y ∈ (layoutBlock S J fuel node V block).2.1) ∧
        (0 < fuel → V.contains (key node) = false → node ∈ new) ∧
        (block ≠ [] → node ∈ new ∨ V.contains (key node) = true ∨
          node ∈ (layoutBlock S J fuel node V block).2.1)
  | 0, node, V, block, hpre => by
      obtain ⟨b, rest, rfl, _⟩ := hpre.resolve_left (Nat.lt_irrefl 0)
      refine ⟨[], by simp [layoutBlock], List.nodup_nil, by simp, ?_, by simp [layoutBlock],
        by simp [layoutBlock], by simp, by simp, by simp [layoutBlock]⟩
      intro y; simp [layoutBlock]
  | fuel + 1, node, V, block, _ => by
      by_cases hv : V.contains (key node) = true
      · refine ⟨[], by simp [layoutBlock, hv], List.nodup_nil, by simp, ?_,
          by simp [layoutBlock, hv], by simp [layoutBlock, hv], by simp, by simp [hv],
          by simp [hv]⟩
        intro y; simp [layoutBlock, hv]
      have hv' : V.contains (key node) = false := by simpa using hv
      have hpot := pot_insert S V node hv'
      cases hbt : branchTarget ((PTree.get node S.fn_code).getD []) with
      | none =>
          have hl : layoutBlock S J (fuel + 1) node V block =
              ((node :: block).reverse, succ S node, V.insert (key node)) := by
            simp only [layoutBlock, hv', Bool.false_eq_true, ↓reduceIte, hbt, succ]
          rw [hl]
          refine ⟨[node], by simp, (by simp), by simpa using hv', ?_, ?_, ?_, ?_,
            by simp, by simp⟩
          · intro y; rw [contains_insert_iff]; simp [or_comm]
          · simp; omega
          · simp
          · intro x hx y hy; simp at hx; subst hx; exact Or.inr (Or.inr hy)
      | some target =>
          have hsucc : succ S node = [target] := successors_of_branchTarget _ _ hbt
          by_cases hj : J.contains (key target) = true
          · have hl : layoutBlock S J (fuel + 1) node V block =
                ((node :: block).reverse, [target], V.insert (key node)) := by
              simp only [layoutBlock, hv', Bool.false_eq_true, ↓reduceIte, hbt, hj]
            rw [hl]
            refine ⟨[node], by simp, (by simp), by simpa using hv', ?_, ?_, ?_, ?_,
              by simp, by simp⟩
            · intro y; rw [contains_insert_iff]; simp [or_comm]
            · simp; omega
            · simp [hsucc]
            · intro x hx y hy; simp at hx; subst hx; rw [hsucc] at hy
              exact Or.inr (Or.inr hy)
          · have hj' : J.contains (key target) = false := by simpa using hj
            have hl : layoutBlock S J (fuel + 1) node V block =
                layoutBlock S J fuel target (V.insert (key node)) (node :: block) := by
              simp only [layoutBlock, hv', Bool.false_eq_true, ↓reduceIte, hbt, hj']
            rw [hl]
            obtain ⟨new, h1, h2, h3, h4, h5, h6, h7, _, h9⟩ :=
              layout_spec J fuel target (V.insert (key node)) (node :: block)
                (Or.inr ⟨node, block, rfl, hsucc⟩)
            have hfresh : ∀ x ∈ new, V.contains (key x) = false ∧ x ≠ node := by
              intro x hx
              have := h3 x hx
              rw [Std.HashSet.contains_insert] at this
              simp only [Bool.or_eq_false_iff] at this
              exact ⟨this.2, fun h => by subst h; simp at this⟩
            refine ⟨node :: new, by rw [h1]; simp, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
            · exact List.nodup_cons.mpr ⟨fun h => (hfresh node h).2 rfl, h2⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hv'
              · exact (hfresh x hx).1
            · intro y; rw [h4, contains_insert_iff]
              constructor
              · rintro ((h | h) | ⟨x, hx, hxy⟩)
                · exact Or.inr ⟨node, .head _, h⟩
                · exact Or.inl h
                · exact Or.inr ⟨x, .tail _ hx, hxy⟩
              · rintro (h | ⟨x, hx, hxy⟩)
                · exact Or.inl (Or.inr h)
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact Or.inl (Or.inl hxy)
                  · exact Or.inr ⟨x, hx, hxy⟩
            · simp only [List.map_cons, List.sum_cons]; omega
            · simp only [List.map_cons, List.sum_cons, hsucc, List.length_singleton]
              simp only [reduceCtorEq, ↓reduceIte] at h6
              omega
            · intro x hx y hy
              have lift : ∀ y, (y ∈ new ∨ (V.insert (key node)).contains (key y) = true ∨
                  y ∈ (layoutBlock S J fuel target (V.insert (key node)) (node :: block)).2.1) →
                  y ∈ node :: new ∨ V.contains (key y) = true ∨
                  y ∈ (layoutBlock S J fuel target (V.insert (key node)) (node :: block)).2.1 := by
                intro y h
                rcases h with h | h | h
                · exact Or.inl (.tail _ h)
                · rcases (contains_insert_iff _ _ _).mp h with h | h
                  · exact Or.inl (by rw [key_inj h]; exact .head _)
                  · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
              rcases List.mem_cons.mp hx with rfl | hx
              · rw [hsucc] at hy; simp at hy; subst hy
                exact lift _ (h9 (by simp))
              · exact lift _ (h7 x hx y hy)

/-- The output of the traversal, as a list of nodes. -/
def nodesOf (blocks : List (Nat × List positive)) : List positive := blocks.flatMap Prod.snd

theorem visit_spec (J : Std.HashSet Nat) (bound : Nat) (hbound : 0 < bound) :
    ∀ (fuel : Nat) (pending : List positive) (V : Std.HashSet Nat)
      (blocks : List (Nat × List positive)),
      (nodesOf blocks).Nodup →
      (∀ y, V.contains y = true ↔ ∃ x ∈ nodesOf blocks, key x = y) →
      (∀ x ∈ nodesOf blocks, ∀ y ∈ succ S x, y ∈ nodesOf blocks ∨ y ∈ pending) →
      pending.length + pot S V ≤ fuel →
      let R := nodesOf (enumerateBlocks.visit S bound J fuel pending V blocks)
      R.Nodup ∧ (∀ x ∈ R, ∀ y ∈ succ S x, y ∈ R) ∧ (∀ x ∈ nodesOf blocks, x ∈ R) ∧
        (∀ x ∈ pending, x ∈ R)
  | 0, pending, V, blocks, hnd, _, hcl, hfuel => by
      have : pending = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp only [enumerateBlocks.visit]
      exact ⟨hnd, fun x hx y hy => (hcl x hx y hy).resolve_right (by simp), fun _ h => h,
        by simp⟩
  | fuel + 1, [], V, blocks, hnd, _, hcl, _ => by
      simp only [enumerateBlocks.visit]
      exact ⟨hnd, fun x hx y hy => (hcl x hx y hy).resolve_right (by simp), fun _ h => h,
        by simp⟩
  | fuel + 1, node :: pending, V, blocks, hnd, hV, hcl, hfuel => by
      by_cases hv : V.contains (key node) = true
      · have hnode : node ∈ nodesOf blocks := by
          obtain ⟨x, hx, hxy⟩ := (hV _).mp hv
          rw [← key_inj hxy]; exact hx
        simp only [enumerateBlocks.visit, hv, ↓reduceIte]
        obtain ⟨r1, r2, r3, r4⟩ := visit_spec J bound hbound fuel pending V blocks hnd hV
          (fun x hx y hy => by
            rcases hcl x hx y hy with h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl hnode
              · exact Or.inr h)
          (by simp at hfuel; omega)
        refine ⟨r1, r2, r3, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact r3 _ hnode
        · exact r4 x hx
      · have hv' : V.contains (key node) = false := by simpa using hv
        obtain ⟨new, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
          layout_spec S J bound node V [] (Or.inl hbound)
        simp only [List.reverse_nil, List.nil_append] at h1
        simp only [enumerateBlocks.visit, hv', Bool.false_eq_true, ↓reduceIte]
        have hnew : (layoutBlock S J bound node V []).1 = new := h1
        generalize hL : layoutBlock S J bound node V [] = L at *
        obtain ⟨blk, succs, V'⟩ := L
        simp only at hnew h4 h5 h6 h7
        subst hnew
        simp only [↓reduceIte, Nat.add_zero] at h6
        have hnodes : nodesOf ((blk.foldl (fun minimum node => min minimum (posToNat node))
            (posToNat node), blk) :: blocks) = blk ++ nodesOf blocks := by
          simp [nodesOf]
        have hdisj : ∀ x ∈ blk, x ∉ nodesOf blocks := by
          intro x hx hO
          have := (hV (key x)).mpr ⟨x, hO, rfl⟩
          rw [h3 x hx] at this; cases this
        obtain ⟨r1, r2, r3, r4⟩ := visit_spec J bound hbound fuel (succs ++ pending) V'
          ((blk.foldl (fun minimum node => min minimum (posToNat node)) (posToNat node), blk) ::
            blocks)
          (by rw [hnodes]; exact List.nodup_append.mpr ⟨h2, hnd, fun x hx y hy hxy =>
            hdisj x hx (hxy ▸ hy)⟩)
          (by
            intro y; rw [h4, hnodes, hV]
            constructor
            · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
              · exact ⟨x, List.mem_append_right _ hx, h⟩
              · exact ⟨x, List.mem_append_left _ hx, h⟩
            · rintro ⟨x, hx, h⟩
              rcases List.mem_append.mp hx with hx | hx
              · exact Or.inr ⟨x, hx, h⟩
              · exact Or.inl ⟨x, hx, h⟩)
          (by
            intro x hx y hy
            rw [hnodes] at hx ⊢
            rcases List.mem_append.mp hx with hx | hx
            · rcases h7 x hx y hy with h | h | h
              · exact Or.inl (List.mem_append_left _ h)
              · obtain ⟨z, hz, hzy⟩ := (hV _).mp h
                rw [← key_inj hzy]; exact Or.inl (List.mem_append_right _ hz)
              · exact Or.inr (List.mem_append_left _ h)
            · rcases hcl x hx y hy with h | h
              · exact Or.inl (List.mem_append_right _ h)
              · rcases List.mem_cons.mp h with rfl | h
                · exact Or.inl (List.mem_append_left _ (h8 hbound hv'))
                · exact Or.inr (List.mem_append_right _ h))
          (by simp only [List.length_append, List.length_cons] at hfuel ⊢; omega)
        refine ⟨r1, r2, fun x hx => r3 x (by rw [hnodes]; exact List.mem_append_right _ hx), ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact r3 _ (by rw [hnodes]; exact List.mem_append_left _ (h8 hbound hv'))
        · exact r4 x (List.mem_append_right _ hx)

theorem foldl_add_sum {B : Type} (g : B → Nat) :
    ∀ (l : List B) (a : Nat), l.foldl (fun c e => c + g e) a = a + (l.map g).sum
  | [], a => rfl
  | e :: l, a => by
      simp only [List.foldl, List.map_cons, List.sum_cons]
      rw [foldl_add_sum g l]; omega

/-- The traversal's output has no duplicate, contains the entry, and is closed
under successors. -/
theorem enumerateBlocks_spec :
    (enumerateBlocks S).Nodup ∧ S.fn_entrypoint ∈ enumerateBlocks S ∧
      ∀ x ∈ enumerateBlocks S, ∀ y ∈ succ S x, y ∈ enumerateBlocks S := by
  unfold enumerateBlocks
  dsimp only
  generalize hJ : CompCert4Lean.Prototype.joinPoints S = J
  have hedges : (PTree.elements S.fn_code).foldl
      (fun count (x : positive × LTL.bblock) => count + (LTL.successors_block x.2).length) 0 =
      pot S {} := by
    rw [foldl_add_sum (fun x : positive × LTL.bblock => (LTL.successors_block x.2).length)]
    unfold pot
    simp [Std.HashSet.contains_empty]
  have hlen : ([S.fn_entrypoint] : List positive).length = 1 := rfl
  obtain ⟨r1, r2, _, r4⟩ := visit_spec S J ((PTree.elements S.fn_code).length + 1)
    (by omega) ((PTree.elements S.fn_code).foldl
      (fun count (x : positive × LTL.bblock) => count + (LTL.successors_block x.2).length) 0 + 1)
    ([S.fn_entrypoint] : List positive) {} [] List.nodup_nil
    (by intro y; simp [nodesOf, Std.HashSet.contains_empty]) (by simp [nodesOf])
    (by omega)
  have hperm := List.Perm.flatMap_right Prod.snd (List.mergeSort_perm
    (enumerateBlocks.visit S ((PTree.elements S.fn_code).length + 1) J
      ((PTree.elements S.fn_code).foldl
        (fun count (x : positive × LTL.bblock) => count + (LTL.successors_block x.2).length) 0 + 1)
      ([S.fn_entrypoint] : List positive) {} [])
    (fun left right => decide (left.1 ≥ right.1)))
  refine ⟨hperm.nodup_iff.mpr r1, hperm.mem_iff.mpr (r4 _ (.head _)), ?_⟩
  intro x hx y hy
  exact hperm.mem_iff.mpr (r2 x (hperm.mem_iff.mp hx) y hy)

end Traversal

/-! ## The proposal passes -/

/-- Every node reachable from the entry is in the traversal's output. -/
theorem enumerateBlocks_reachable (S : LTL.function) (n : positive)
    (h : Kildall.reachable S.fn_code LTL.successors_block S.fn_entrypoint n) :
    n ∈ CompCert4Lean.Prototype.enumerateBlocks S := by
  obtain ⟨_, hentry, hclosed⟩ := enumerateBlocks_spec S
  suffices ∀ n1 n2, Kildall.reachable S.fn_code LTL.successors_block n1 n2 →
      n1 ∈ CompCert4Lean.Prototype.enumerateBlocks S →
      n2 ∈ CompCert4Lean.Prototype.enumerateBlocks S from this _ _ h hentry
  intro n1 n2 hr
  induction hr with
  | reachable_refl => exact id
  | reachable_left n1 n2 n3 i hcode hsucc _ ih =>
      intro h1
      apply ih
      apply hclosed n1 h1
      simp only [succ, hcode, Option.getD]
      exact hsucc

/-- **The prototype's enumeration passes Linearize's validation** whenever the
Kildall reachability analysis converges. -/
theorem enumerateBlocks_valid (f : LTL.function) (hconv : Linearize.reachable_aux f ≠ none) :
    ∃ enum, Linearize.enumerate CompCert4Lean.Prototype.enumeration f = .OK enum := by
  obtain ⟨rs, hrs⟩ := Option.ne_none_iff_exists'.mp hconv
  obtain ⟨hnd, _, _⟩ := enumerateBlocks_spec f
  obtain ⟨s, hs, hmem⟩ := nodeset_of_list_ok (CompCert4Lean.Prototype.enumerateBlocks f)
    Linearize.Nodeset.empty hnd (fun x _ hx => Linearize.Nodeset.empty_1_proof x hx)
  have hcheck : Linearize.check_reachable f rs s = true := by
    apply check_reachable_ok
    intro pc i _ hr
    exact (hmem pc).mpr (Or.inr (enumerateBlocks_reachable f pc
      (reachable_aux_sound f rs hrs pc hr)))
  refine ⟨CompCert4Lean.Prototype.enumerateBlocks f, ?_⟩
  unfold Linearize.enumerate Linearize.enumerateWithProposal Linearize.enumerate_aux
    Linearize.reachable
  simp only [hrs, CompCert4Lean.Prototype.enumeration]
  rw [hs]
  simp only [hcheck, ↓reduceIte]

end CompCert4Lean.Prototype.EnumerateValid
