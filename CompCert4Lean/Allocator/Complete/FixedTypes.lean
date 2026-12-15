import CompCert4Lean.Allocator.Complete.FixedKinds
import CompCert4Lean.Allocator.Complete.AsmgenSpill

/-!
# Slot-fixed variables have their slot's type

`buildXTL` creates a fixed variable only through `fixed l`, with type `Loc.type l`; so a variable
fixed to a slot `S sl o ty` has type `ty` (`buildXTL_fixTy`). The traversal mirrors
`FixedKinds.buildXTL_nl`.
-/

namespace CompCert4Lean.Allocator.Complete.FixedTypes

open CompCert4Lean.Allocator.Complete XTLFixed
open Common.AST Backend.Locations X86.Machregs

def J (s : BuildState) : Prop := BInv s ∧ AsmgenSpill.FixTy s.variables

theorem ft_push {v : Array Variable} (h : AsmgenSpill.FixTy v) (x : Variable)
    (hx : ∀ sl o ty, x.fixed = some (.S sl o ty) → x.type = ty) : AsmgenSpill.FixTy (v.push x) := by
  intro i y hi sl o ty hf
  rw [Array.getElem?_push] at hi
  split at hi
  · cases hi; exact hx sl o ty hf
  · exact h i y hi sl o ty hf

theorem fixed_vars (l : loc) (s : BuildState) (hs : BInv s) {a : Nat} {s' : BuildState}
    (h : (fixed l).run s = .ok (a, s')) :
    s'.variables = s.variables ∨ s'.variables = s.variables.push { type := Loc.type l, fixed := some l } := by
  obtain ⟨locs, hfl, -⟩ := hs
  simp only [fixed, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, hfl, Option.isNone_some, Bool.false_eq_true, ite_false] at h
  rw [← Array.forIn_toList] at h
  obtain ⟨r, hr, -⟩ := fixed_loop l locs.toList s
  rw [hr] at h
  dsimp only at h
  cases hr1 : r.1 with
  | some k =>
      rw [hr1] at h
      simp [StateT.pure, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact .inl rfl
  | none =>
      rw [hr1] at h
      simp [StateT.bind, StateT.pure, set, StateT.set, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact .inr rfl

theorem pres_fixedJ (l : loc) : Pres J (fixed l) := by
  unfold Pres
  intro s hs a s' h
  refine ⟨?_, ?_⟩
  · have := pres_fixed l; unfold Pres at this; exact this s hs.1 a s' h
  · rcases fixed_vars l s hs.1 h with h1 | h1 <;> rw [h1]
    · exact hs.2
    · exact ft_push hs.2 _ (fun sl o ty he => by cases he; rfl)

theorem pres_freshJ (t : typ) : Pres J (fresh t) := by
  have hb := pres_fresh t
  unfold Pres at hb ⊢
  intro s hs a s' h
  refine ⟨hb s hs.1 a s' h, ?_⟩
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  exact ft_push hs.2 _ (fun sl o ty he => by cases he)

theorem pres_fixedPairsJ (L : List (rpair loc)) :
    Pres J (fixedPairs L) := by
  unfold fixedPairs
  suffices ∀ L' : List (rpair loc), (∀ p ∈ L', p ∈ L) → Pres J (L'.mapM fun
      | .One location => fixed location
      | .Twolong _ _ => throw "split-long calling convention is outside the x86-64 profile") from
    this L (fun _ h => h)
  intro L' hsub
  induction L' with
  | nil => simpa [List.mapM_nil] using pres_pure J ([] : List Nat)
  | cons p L' ih =>
      rw [List.mapM_cons]
      refine pres_bind ?_ fun b => pres_bind (ih fun q hq => hsub q (.tail _ hq)) fun _ => pres_pure _ _
      split
      · exact pres_fixedJ _
      · exact pres_throw _ _

theorem pres_resultLocationJ (sg : signature) : Pres J (resultLocation sg) := by
  unfold resultLocation; split
  · exact pres_pure _ _
  · exact pres_throw _ _

theorem pres_parallelJ (a b : List Nat) : Pres J (parallel a b) := by
  unfold parallel
  have tail : ∀ u : PUnit, Pres J (match a, b with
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
    · exact pres_bind (pres_freshJ _) fun _ => pres_bind (pres_freshJ _) fun _ => pres_pure _ _
  dsimp only
  split
  · exact tail PUnit.unit
  · exact pres_bind (pres_throw _ _) tail

macro "presFT_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply pres_freshJ
  | with_reducible apply pres_fixedPairsJ
  | with_reducible apply pres_resultLocationJ
  | with_reducible apply pres_parallelJ
  | with_reducible apply pres_monadLift
  | with_reducible apply pres_lift
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_bind
  | with_reducible apply pres_ite
  | split))

theorem pres_makeBlockJ cfg sg types ranges info ins :
    Pres J (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  presFT_tac

theorem buildXTL_fixTy {cfg : Config.CompilerConfig} {src : Backend.RTL.function}
    {types : Backend.RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    AsmgenSpill.FixTy f.variables := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  have h0 : J { variables := R.variables, fixedLocations := some fixedMachineLocations } := by
    refine ⟨binv_init hV, AsmgenSpill.FixTy.ext ?_ hV⟩
    intro i x hx sl o ty hf
    simp only [initialVars, List.getElem?_toArray, Array.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨m, -, rfl⟩ := hx
    cases hf
  have key : ∀ m : BuildM (Array XBlock), Pres J m →
      m.run { variables := R.variables, fixedLocations := some fixedMachineLocations } = .ok a →
      J a.2 := fun m hm hx => by unfold Pres at hm; exact hm _ h0 _ _ hx
  have hb : J a.2 := by
    refine key _ ?_ hx
    refine pres_bind ?_ fun _ => ?_
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine pres_forIn' _ _ _ fun _ _ _ => ?_
      exact pres_bind (pres_makeBlockJ ..) fun _ => pres_pure _ _
    · repeat (first
        | (intro _)
        | (dsimp only)
        | with_reducible apply pres_fixedPairsJ
        | with_reducible apply pres_parallelJ
        | with_reducible apply pres_throw
        | with_reducible apply pres_pure
        | with_reducible apply pres_bind
        | split)
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact hb.2

end CompCert4Lean.Allocator.Complete.FixedTypes
