import CompCert4Lean.Allocator.SpillReuse

set_option autoImplicit false

/-!
# Reload equations hold their current values' keys in the filtered holds

`SpillReuse` shows that reload-equation temporaries hold their values' keys in the *unfiltered*
holds. In the annotation's own holds (`holdsStep`), defining a range root removes its keys from
every temporary. An equation whose value is another range root of the same register then loses
its key, but that value is stale: the register's current range is the one just defined.

Here the invariant asks for the key only for equations whose value is *current*. A value is
current when it was current at the start of the block, or has been defined in the block so far,
and the code emitted so far defines no other range root with one of its keys (`Cur`). Between
emitting a definition of a root and killing its equations, that root is *pending* (`PK`).
-/

namespace CompCert4Lean.Allocator.FilteredReuse

open Common.AST
open CompCert4Lean.Allocator BudgetAnnotation SpillTraversal SpillShape SpillReuse

/-! ## The filtered holds step -/

section StepFacts

variable {origin : Array (List Nat)}

theorem nonroot_origin {x : Nat} (h : NonRoot origin x) : origin[x]?.getD [] = [] := by
  cases ho : origin[x]? with
  | none => rfl
  | some l =>
      cases l with
      | nil => rfl
      | cons k l => exact absurd ho (h k l)

theorem getD_holds_map (G : Holds) (f : Nat → List Nat → List Nat) (y : Nat)
    (hf : ∀ z, f z [] = []) : (G.map f).getD y [] = f y (G.getD y []) := by
  rw [Std.TreeMap.getD_map, Std.TreeMap.getD_eq_getD_getElem?]
  cases G[y]? with
  | none => simp [hf]
  | some l => rfl

/-- `setHolds` at `x` keeps the keys of another variable outside `x`'s origin. -/
theorem setHolds_keep {x y : Nat} {keys : List Nat} {G : Holds} (h : x ≠ y) {k : Nat}
    (hk : k ∈ G.getD y []) (hko : k ∉ origin[x]?.getD []) :
    k ∈ (setHolds origin x keys G).getD y [] := by
  unfold setHolds
  split
  · rename_i d hd
    rw [getD_holds_map _ _ _ (fun _ => rfl)]
    refine List.mem_filter.2 ⟨hk, ?_⟩
    rw [hd] at hko
    simpa using hko
  · rw [Std.TreeMap.getD_insert]
    split
    · next he => rw [Nat.compare_eq_eq] at he; exact absurd he h
    · exact hk

theorem setHolds_self {x : Nat} {keys : List Nat} {G : Holds} (hx : NonRoot origin x) :
    (setHolds origin x keys G).getD x [] = keys := by
  unfold setHolds
  split
  · next d hd => exact absurd hd (hx _ _)
  · rw [Std.TreeMap.getD_insert]
    split
    · rfl
    · next he => exact absurd (Nat.compare_eq_eq.2 rfl) he

/-- The variables `holdsStep` sets at `ins`: its definitions, and a spill's source. -/
def hitVars : XInstruction → List Nat
  | .spill tmp v => [v, tmp]
  | ins => xtlDefs ins

/-- No key of a variable `ins` sets. -/
def Unhit (origin : Array (List Nat)) (ins : XInstruction) (k : Nat) : Prop :=
  ∀ d ∈ hitVars ins, k ∉ origin[d]?.getD []

theorem foldl_pairs_keep (t k : Nat) :
    ∀ (l : List (Nat × List Nat)) (G : Holds), (∀ p ∈ l, p.1 ≠ t ∧ k ∉ origin[p.1]?.getD []) →
      k ∈ G.getD t [] →
      k ∈ (l.foldl (fun holds (p : Nat × List Nat) => match p with
        | (d, keys) => setHolds origin d keys holds) G).getD t []
  | [], _, _, hk => hk
  | (d, keys) :: rest, G, h, hk => by
      simp only [List.foldl_cons]
      refine foldl_pairs_keep t k rest _ (fun p hp => h p (by simp [hp])) ?_
      have := h (d, keys) (by simp)
      exact setHolds_keep this.1 hk this.2

theorem foldl_list_keep (t k : Nat) :
    ∀ (l : List Nat) (G : Holds), (∀ d ∈ l, d ≠ t ∧ k ∉ origin[d]?.getD []) →
      k ∈ G.getD t [] →
      k ∈ (l.foldl (fun holds d => setHolds origin d [] holds) G).getD t []
  | [], _, _, hk => hk
  | d :: rest, G, h, hk => by
      simp only [List.foldl_cons]
      refine foldl_list_keep t k rest _ (fun d' hd => h d' (by simp [hd])) ?_
      have := h d (by simp)
      exact setHolds_keep this.1 hk this.2

/-- A non-root keeps a key across an instruction that defines neither it nor a root with that
key. -/
theorem step_keep {t k : Nat} {G : Holds} {ins : XInstruction} (ht : NonRoot origin t)
    (hdef : t ∉ xtlDefs ins) (hun : Unhit origin ins k) (hk : k ∈ G.getD t []) :
    k ∈ (holdsStep origin G ins).getD t [] := by
  cases ins with
  | move s d | reload s d =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      exact setHolds_keep (Ne.symm hdef) hk (hun d (by simp [hitVars, xtlDefs]))
  | spill tmp v =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      simp only [holdsStep]
      have h1 := setHolds_keep (keys := []) (Ne.symm hdef) hk (hun v (by simp [hitVars]))
      by_cases htmp : tmp = t
      · subst htmp
        rw [setHolds_self ht, holdsOf_nonroot ht]
        exact List.mem_append_left _ h1
      · exact setHolds_keep htmp h1 (hun tmp (by simp [hitVars]))
  | parmove sources destinations _ _ =>
      simp only [xtlDefs] at hdef
      simp only [holdsStep]
      exact foldl_pairs_keep t k _ _ (fun p hp => ⟨fun e => hdef (e ▸ mem_zip_fst hp),
        hun p.1 (by simpa [hitVars, xtlDefs] using mem_zip_fst hp)⟩) hk
  | op _ _ d | load _ _ _ d =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      exact setHolds_keep (Ne.symm hdef) hk (hun d (by simp [hitVars, xtlDefs]))
  | call _ _ _ results =>
      simp only [xtlDefs] at hdef
      exact foldl_list_keep t k _ _ (fun d hd => ⟨fun e => hdef (e ▸ hd),
        hun d (by simpa [hitVars, xtlDefs] using hd)⟩) hk
  | builtin _ _ result =>
      simp only [xtlDefs] at hdef
      exact foldl_list_keep t k _ _ (fun d hd => ⟨fun e => hdef (e ▸ hd),
        hun d (by simpa [hitVars, xtlDefs] using hd)⟩) hk
  | store | tailcall | cond | jumptable | ret | branch => exact hk

theorem step_spill {t v : Nat} {G : Holds} (ht : NonRoot origin t) :
    ∀ k ∈ origin[v]?.getD [], k ∈ (holdsStep origin G (.spill t v)).getD t [] := by
  intro k hk
  simp only [holdsStep]
  rw [setHolds_self ht]
  by_cases hc : (holdsOf origin (setHolds origin v [] G) t).contains k = true
  · exact List.mem_append_left _ (List.contains_iff_mem.1 hc)
  · refine List.mem_append_right _ (List.mem_filter.2 ⟨origin_sub_holdsOf hk, ?_⟩)
    simpa using hc

theorem step_reload {t v : Nat} {G : Holds} (ht : NonRoot origin t) :
    ∀ k ∈ origin[v]?.getD [], k ∈ (holdsStep origin G (.reload v t)).getD t [] := by
  intro k hk
  simp only [holdsStep]
  rw [setHolds_self ht]
  exact origin_sub_holdsOf hk

end StepFacts

end CompCert4Lean.Allocator.FilteredReuse
