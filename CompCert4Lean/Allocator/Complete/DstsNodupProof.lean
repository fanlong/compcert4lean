import CompCert4Lean.Allocator.Complete.SlotBuild
import CompCert4Lean.Allocator.Complete.SpillPreserve
import CompCert4Lean.Allocator.Complete.MoveSideProof
import CompCert4Lean.Allocator.Complete.XTLEdgeProof

set_option autoImplicit false

/-!
# Parallel moves have distinct destinations (`MoveSideProof.DstsNodupFacts`)

Outside the entry block, `buildXTL` emits a parallel move only before a call or tail call, and
its destinations are the variables `fixedPairs` returns for `loc_arguments`. Those locations are
pairwise disjoint (`ConventionsFacts.loc_arguments_disjoint`), and `fixed` gives one variable per
location, so the destinations are distinct. Dead-code elimination keeps a sublist of the moves,
and spill rounds copy parallel moves unchanged.
-/

namespace CompCert4Lean.Allocator.Complete.DstsNodup

open CompCert4Lean.Backend CompCert4Lean.Backend.Locations CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete.SlotBuild CompCert4Lean.Allocator.Complete.XTLFixed
open CompCert4Lean.Allocator.Complete.BudgetAnnotation

/-- A parallel move's destinations are distinct. -/
def DN (x : XInstruction) : Prop := ∀ ss ds it ft, x = .parmove ss ds it ft → ds.Nodup

def AllDN (c : List XInstruction) : Prop := ∀ x ∈ c, DN x

theorem allDN_append {a b : List XInstruction} : AllDN (a ++ b) ↔ AllDN a ∧ AllDN b := by
  simp only [AllDN, List.mem_append, or_imp, forall_and]

theorem allDN_moveList {a b : List Nat} {c : List XInstruction} (h : moveList a b = .ok c) :
    AllDN c := by
  intro x hx ss ds it ft he
  obtain ⟨s, d, rfl, -, -⟩ := (moveList_ok h).2 x hx
  cases he

theorem ht_moveList_dn {Inv : Array Variable → Prop} {a b : List Nat} :
    HT Inv (fun c V => Inv V ∧ AllDN c) (monadLift (moveList a b) : BuildM _) :=
  ht_lift fun _ hc _ h => ⟨h, allDN_moveList hc⟩

theorem allDN_par {V : Array Variable} {srcs dsts : List Nat} {c : List XInstruction}
    (h : ParShape V srcs dsts c) (hd : dsts.Nodup) : AllDN c := by
  rcases h with ⟨rfl, _⟩ | ⟨s, d, rfl, _, _⟩ | ⟨it, ft, rfl, _, _, _⟩
  · intro x hx; cases hx
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; intro _ _ _ _ h; cases h
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; intro _ _ _ _ h; cases h; exact hd

/-- `fixedPairs` of pairwise disjoint locations returns distinct variables. -/
theorem fixedList_nodup {V : Array Variable} : ∀ {L : List (rpair loc)} {xs : List Nat},
    FixedList V L xs →
    L.Pairwise (fun p q => ∀ a b, p = .One a → q = .One b → Loc.diff a b) → xs.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _ :: _, x :: _, .cons ⟨l, hp, hx⟩ t, hpw => by
      refine List.nodup_cons.2 ⟨fun hmem => ?_, fixedList_nodup t (List.pairwise_cons.1 hpw).2⟩
      obtain ⟨q, hq, l', hq', hy⟩ := t.mem x hmem
      rw [hx] at hy; cases hy
      exact Loc.same_not_diff l ((List.pairwise_cons.1 hpw).1 q hq l l hp hq')

theorem ht_makeBlock_dn (cfg : Config.CompilerConfig) (sg : Common.AST.signature)
    (types : RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo) (ins : RTL.instruction) :
    HT (fun _ => True) (fun code _ => AllDN code) (makeBlock cfg sg types ranges info ins) := by
  have hR : Mono (fun _ : Array Variable => True) := fun _ _ _ _ => trivial
  unfold makeBlock
  split
  all_goals
    dsimp only
    split
    rotate_left
    · exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false
  case h_1.isTrue => exact ht_pure fun _ _ => by simp [AllDN, DN]
  case h_2.isTrue =>
    exact ht_bind ht_moveList_dn fun _ => ht_pure fun _ h => allDN_append.2 ⟨h.2, by simp [AllDN, DN]⟩
  case h_3.isTrue =>
    generalize Allocator.operationConstraints _ = oc
    obtain ⟨ac, rc⟩ := oc
    dsimp only
    split
    all_goals
      (try refine ht_bind (ht_fresh hR _) fun _ => ?_)
      rw [pure_bind]
      refine ht_bind ht_moveList_dn fun c1 => ht_bind ht_moveList_dn fun c2 => ht_pure fun _ h => ?_
      simp only [allDN_append]
      exact ⟨⟨⟨h.1.2, by simp [AllDN, DN]⟩, h.2⟩, by simp [AllDN, DN]⟩
  case h_4.isTrue => exact ht_pure fun _ _ => by simp [AllDN, DN]
  case h_5.isTrue => exact ht_pure fun _ _ => by simp [AllDN, DN]
  case h_6.isTrue =>
    rename_i sg' callee args dst succ _
    obtain ⟨m, hm'⟩ := resultLocation_eq sg'
    refine ht_bind (ht_fixedPairs _ hR) fun locs => ?_
    rw [hm', pure_bind]
    refine ht_bind (ht_parallel (Inv := fun V => True ∧ FixedList V _ locs)
      (fun V V' h he => ⟨trivial, fixedList_mono he h.2⟩) _ _) fun c1 => ?_
    refine ht_bind (ht_parallel (Inv := fun V => (True ∧ FixedList V _ locs) ∧
      ParShape V _ locs c1) (fun V V' h he => ⟨⟨trivial, fixedList_mono he h.1.2⟩,
        parShape_mono he h.2⟩) _ _) fun c2 => ?_
    refine ht_pure fun V h => ?_
    have hnd := fixedList_nodup h.1.1.2 (ConventionsFacts.loc_arguments_disjoint cfg sg').2
    simp only [allDN_append]
    exact ⟨⟨⟨allDN_par h.1.2 hnd, by simp [AllDN, DN]⟩, allDN_par h.2 (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)⟩,
      by simp [AllDN, DN]⟩
  case h_7.isTrue =>
    rename_i sg' callee args _
    refine ht_bind (ht_fixedPairs _ hR) fun locs => ?_
    refine ht_bind (ht_parallel (Inv := fun V => True ∧ FixedList V _ locs)
      (fun V V' h he => ⟨trivial, fixedList_mono he h.2⟩) _ _) fun c1 => ?_
    refine ht_pure fun V h => ?_
    have hnd := fixedList_nodup h.1.2 (ConventionsFacts.loc_arguments_disjoint cfg sg').2
    exact allDN_append.2 ⟨allDN_par h.2 hnd, by simp [AllDN, DN]⟩
  case h_8.isTrue =>
    refine ht_bind ht_moveList_dn fun c1 => ht_bind ht_moveList_dn fun c2 => ht_pure fun _ h => ?_
    simp only [allDN_append]
    exact ⟨⟨⟨h.1.2, by simp [AllDN, DN]⟩, h.2⟩, by simp [AllDN, DN]⟩
  case h_9.isTrue => exact ht_pure fun _ _ => by simp [AllDN, DN]
  case h_10.isTrue => exact ht_pure fun _ _ => by simp [AllDN, DN]
  case h_11.isTrue => exact ht_pure fun _ _ => by simp [AllDN, DN]
  case h_12.isTrue =>
    obtain ⟨m, hm'⟩ := resultLocation_eq sg
    rw [hm', pure_bind]
    refine ht_bind (ht_parallel hR _ _) fun c => ht_pure fun V h => ?_
    exact allDN_append.2 ⟨allDN_par h.2 (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩), by simp [AllDN, DN]⟩

/-- Parallel moves outside the entry block of `buildXTL`'s output have distinct destinations. -/
theorem buildXTL_dn {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {X : XFunction} (h : buildXTL cfg src types = .ok X) :
    ∀ k b, X.blocks[k]? = some b → k ≠ X.entry → AllDN b.instructions := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  let Inv : Array XBlock → Array Variable → Prop := fun bs _ => ∀ b ∈ bs.toList, AllDN b.instructions
  refine ((?_ : HT (Inv #[]) (fun bs _ => ∀ k b, bs[k]? = some b → k ≠ bs.size - 1 →
      AllDN b.instructions) _) _ (binv_init hV) (by simp [Inv]) _ _ hx).2.2
  refine ht_bind (Q1 := Inv) ?_ fun bs => ?_
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ht_forIn' Inv _ _ _ fun i _ bs => ?_
    refine ht_bind (ht_mono (ht_frame (F := Inv bs) (ht_makeBlock_dn cfg src.fn_sig types R _ _) (fun _ _ h _ => h))
      (fun V h => ⟨trivial, h⟩) (fun _ _ h => h)) fun code => ht_pure fun V h b hb => ?_
    simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact h.2 b hb
    · exact h.1
  · split
    · refine ht_bind (ht_fixedPairs _ (fun _ _ h _ => h)) fun locs => ?_
      refine ht_bind (ht_parallel (Inv := fun V => Inv bs V ∧ FixedList V _ locs)
        (fun V V' h he => ⟨h.1, fixedList_mono he h.2⟩) _ _) fun code => ?_
      refine ht_pure fun V h k b hb hk => ?_
      rw [Array.getElem?_push] at hb
      split at hb
      · rename_i he; exact absurd he (by simpa using hk)
      · obtain ⟨hlt, hm⟩ := Array.getElem?_eq_some_iff.mp hb
        have hmem := Array.getElem_mem_toList hlt
        rw [hm] at hmem
        rcases mem_modify hmem with hb | ⟨b0, hb0, rfl⟩
        · exact h.1.1 b hb
        · exact h.1.1 b0 hb0
    · exact ht_throw _

/-! ## Dead-code elimination and spill rounds -/

theorem dn_of_erase {x y : XInstruction} (h : SpillPreserve.erase y = SpillPreserve.erase x)
    (hx : DN x) : DN y := by
  intro ss ds it ft hy
  subst hy
  cases x <;> simp [SpillPreserve.erase] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact hx _ _ _ _ rfl

theorem map_snd_zip_sublist {α β : Type} : ∀ (ss : List α) (ds : List β),
    ((ss.zip ds).map Prod.snd).Sublist ds
  | [], ds => by simp
  | _ :: _, [] => by simp
  | _ :: ss, d :: ds => by
      simp only [List.zip_cons_cons, List.map_cons]
      exact (map_snd_zip_sublist ss ds).cons_cons d

theorem dn_eliminate (F : XFunction) {x : XInstruction} (A : IndexSet) (hx : DN x) :
    ∀ y ∈ eliminateInstruction F x A, DN y := by
  intro y hy
  rcases SpillPreserve.eliminateInstruction_cases F x A y hy with rfl | he |
    ⟨ss, ds, it, ft, rfl, ⟨s, d, _, rfl⟩ | ⟨pairs, hsub, rfl⟩⟩
  · exact hx
  · exact dn_of_erase he hx
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h
    cases h
    exact ((hsub.map Prod.snd).trans (map_snd_zip_sublist ss ds)).nodup (hx _ _ _ _ rfl)

/-- **`DstsNodupFacts`**: the destinations of every parallel move outside the entry block of the
final round are distinct. -/
theorem dstsNodupFacts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} : MoveSideProof.DstsNodupFacts cfg context f := by
  intro t ht i pre ss ds it ft post ⟨b, hb, hi, hsplit, _⟩
  obtain ⟨types, hbuild⟩ := trace_initial ht
  have hent := (XTLEdge.trace_rel ht).1.entry
  let Q : Nat → XInstruction → Prop := fun k y => k ≠ t.initial.entry → DN y
  have h0 := buildXTL_dn hbuild
  have h1 : SpillPreserve.BlocksQ Q (eliminateDeadCode t.initial t.initialLiveness).1.blocks :=
    SpillPreserve.eliminateDeadCode_preserves _ _ Q fun k b hk x hx A y hy hne =>
      dn_eliminate _ A (h0 k b hk hne x hx) y hy
  have h2 : SpillPreserve.BlocksQ Q t.function.blocks := by
    rcases (TraceConflicts.trace_final ht).1 with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact h1
    · refine SpillPreserve.insertSpills_preserves Q h1 (fun age k b hk x hx => ?_) hs
      refine SpillPreserve.spillInstruction_codeP (fun _ _ => ⟨?_, ?_, ?_⟩) sp age x fun y hy => ?_
      · intro _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
      · exact fun hne => dn_of_erase hy (h1 k b hk x hx hne)
  exact h2 i b hb (.parmove ss ds it ft) (by rw [hsplit]; simp) (by rw [← hent]; exact hi) _ _ _ _ rfl

end CompCert4Lean.Allocator.Complete.DstsNodup
