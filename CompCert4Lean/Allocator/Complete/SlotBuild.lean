import CompCert4Lean.Allocator.Complete.SlotShape
import CompCert4Lean.Allocator.Complete.RangeOrigins

/-!
# `buildXTL` emits blocks meeting `SlotList`

Outgoing-slot variables appear in `buildXTL`'s output only around calls: `fixedPairs` names one
variable per `loc_arguments` location, the parallel move before the call defines exactly those
variables, and only the call uses them. Every other instruction mentions only variables that are
not stack-fixed, except the entry block's parallel move, which reads incoming-slot variables.

`BlockOK` captures this shape, relative to a variable table that only grows. `blockOK_slot` derives
`SlotList` and `NoOutUse` from it, and `buildXTL_slot` shows every block of `buildXTL`'s output is
`BlockOK`.
-/

namespace CompCert4Lean.Allocator.Complete.SlotBuild
open CompCert4Lean.Allocator.Complete ColoringProper XTLFixed SlotSeparation SlotShape ConventionsFacts
open Common.AST Backend Backend.Locations X86.Machregs

/-! ## Partial correctness of build actions -/

/-- A successful run of `m` from a state meeting `BInv` and `P` keeps `BInv`, only extends the
variable table, and meets `Q`. -/
def HT {α : Type} (P : Array Variable → Prop) (Q : α → Array Variable → Prop) (m : BuildM α) : Prop :=
  ∀ s, BInv s → P s.variables → ∀ a s', m.run s = .ok (a, s') →
    BInv s' ∧ Extends s.variables s'.variables ∧ Q a s'.variables

/-- `R` survives extending the variable table. -/
def Mono (R : Array Variable → Prop) : Prop := ∀ V V', R V → Extends V V' → R V'

section HT
variable {α β : Type} {P : Array Variable → Prop} {Q : α → Array Variable → Prop}

theorem ht_pure {a : α} (h : ∀ V, P V → Q a V) : HT P Q (pure a) := by
  intro s hs hp b s' hr
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hs, Extends.refl _, h _ hp⟩

theorem ht_bind {Q1 : α → Array Variable → Prop} {Q2 : β → Array Variable → Prop} {m : BuildM α}
    {k : α → BuildM β} (hm : HT P Q1 m) (hk : ∀ a, HT (Q1 a) Q2 (k a)) : HT P Q2 (m >>= k) := by
  intro s hs hp b s'' h
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next p hpq =>
      obtain ⟨h1, h2, h3⟩ := hm s hs hp p.1 p.2 hpq
      obtain ⟨g1, g2, g3⟩ := hk p.1 p.2 h1 h3 b s'' h
      exact ⟨g1, h2.trans g2, g3⟩

theorem ht_mono {P' : Array Variable → Prop} {Q' : α → Array Variable → Prop} {m : BuildM α}
    (h : HT P Q m) (hP : ∀ V, P' V → P V) (hQ : ∀ a V, Q a V → Q' a V) : HT P' Q' m :=
  fun s hs hp a s' hr => let ⟨h1, h2, h3⟩ := h s hs (hP _ hp) a s' hr; ⟨h1, h2, hQ _ _ h3⟩

theorem ht_throw (e : String) : HT P Q (throw e : BuildM α) := by
  intro s _ _ b s' h
  simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

theorem ht_false {m : BuildM α} : HT (fun _ => False) Q m := fun _ _ h => h.elim

theorem ht_lift {e : Except String α} (h : ∀ a, e = .ok a → ∀ V, P V → Q a V) :
    HT P Q (monadLift e : BuildM α) := by
  intro s hs hp b s' hr
  cases he : e with
  | error _ =>
      rw [he] at hr
      simp [StateT.run, monadLift, MonadLift.monadLift, StateT.lift, Except.bind, bind] at hr
  | ok a =>
      rw [he] at hr
      simp [StateT.run, monadLift, MonadLift.monadLift, StateT.lift, Except.bind, bind, pure,
        Except.pure] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hs, Extends.refl _, h a he _ hp⟩

theorem ht_frame {F : Array Variable → Prop} {m : BuildM α} (h : HT P Q m) (hF : Mono F) :
    HT (fun V => P V ∧ F V) (fun a V => Q a V ∧ F V) m :=
  fun s hs hp a s' hr => let ⟨h1, h2, h3⟩ := h s hs hp.1 a s' hr; ⟨h1, h2, h3, hF _ _ hp.2 h2⟩

theorem ht_forIn' {γ : Type} (I : β → Array Variable → Prop) : ∀ (L : List γ) (init : β)
    (f : (a : γ) → a ∈ L → β → BuildM (ForInStep β)),
    (∀ a h b, HT (I b) (fun st V => I st.value V) (f a h b)) → HT (I init) I (forIn' L init f)
  | [], init, f, _ => by simpa using ht_pure (Q := I) (P := I init) (a := init) fun _ h => h
  | a :: L, init, f, hf => by
      rw [List.forIn'_cons]
      refine ht_bind (hf _ _ _) fun step => ?_
      cases step with
      | done b => exact ht_pure fun _ h => h
      | yield b => exact ht_forIn' I L b _ fun _ _ _ => hf _ _ _

end HT

theorem fixedAt_mono {a b : Array Variable} (he : Extends a b) {x : Nat} {l : loc}
    (h : fixedAt a x = some l) : fixedAt b x = some l := by
  have hx := fixedAt_lt h
  unfold fixedAt at h ⊢; rw [he.2 x hx]; exact h

theorem getD_fixed {V : Array Variable} {x : Nat} {l : loc} (h : fixedAt V x = some l) :
    (V[x]?.getD { type := .Tint }).fixed = some l := by
  unfold fixedAt at h
  cases hx : V[x]? with
  | none => rw [hx] at h; cases h
  | some v => rw [hx] at h; exact h

theorem ht_fresh {Inv : Array Variable → Prop} (hR : Mono Inv) (t : typ) :
    HT Inv (fun x V => Inv V ∧ GoodIn V x) (fresh t) := by
  intro s hs hp a s' h
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  refine ⟨binv_push_unfixed hs t, Extends.push _ _, hR _ _ hp (Extends.push _ _), by simp, ?_⟩
  simp only [Array.getElem?_push, ↓reduceIte, Option.getD_some]
  intro _ _ _ h; cases h

theorem locEqual_eq {l l' : loc} (h : locEqual l l' = true) : l = l' := by
  unfold locEqual at h
  cases hc : Loc.eq l l' with
  | left e => exact e
  | right _ => rw [hc] at h; cases h

theorem fixed_loop' (l : loc) (L : List (loc × Nat)) (s : BuildState) :
    ∃ r, forIn (m := StateT BuildState (Except String)) L ((none : Option Nat), ())
      (fun x _ => if locEqual x.1 l = true then StateT.pure (ForInStep.done (some x.2, ()))
        else StateT.pure (ForInStep.yield (none, ()))) s = .ok (r, s) ∧
      (r.1 = none → ∀ p ∈ L, locEqual p.1 l = false) ∧
      ∀ k, r.1 = some k → ∃ p ∈ L, locEqual p.1 l = true ∧ p.2 = k := by
  induction L with
  | nil => exact ⟨(none, ()), rfl, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons x L ih =>
      rw [List.forIn_cons]
      by_cases hx : locEqual x.1 l = true
      · refine ⟨(some x.2, ()), ?_, fun h => (by cases h), fun k hk => ⟨x, List.mem_cons_self, hx, ?_⟩⟩
        · simp [hx, bind, StateT.bind, StateT.pure, pure, Except.bind, Except.pure]
        · cases hk; rfl
      · obtain ⟨r, hr, hn, hs⟩ := ih
        refine ⟨r, ?_, fun h p hp => ?_, fun k hk => ?_⟩
        · simp only [hx, Bool.false_eq_true, ite_false, bind, StateT.bind]
          exact hr
        · rcases List.mem_cons.1 hp with rfl | hp
          · simpa using hx
          · exact hn h p hp
        · obtain ⟨p, hp, h1, h2⟩ := hs k hk
          exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

theorem ht_fixed {Inv : Array Variable → Prop} (hR : Mono Inv) (l : loc) :
    HT Inv (fun x V => Inv V ∧ fixedAt V x = some l) (fixed l) := by
  intro s hs hp a s' h
  have hb := pres_unfold.1 (pres_fixed l) s hs a s' h
  obtain ⟨locs, hfl, hcov1, _, _, _⟩ := hs
  simp only [fixed, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, hfl, Option.isNone_some, Bool.false_eq_true, ite_false] at h
  rw [← Array.forIn_toList] at h
  obtain ⟨r, hr, _, hsome⟩ := fixed_loop' l locs.toList s
  rw [hr] at h
  dsimp only at h
  cases hr1 : r.1 with
  | some k =>
      rw [hr1] at h
      simp [StateT.pure, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p, hpL, hpe, rfl⟩ := hsome k hr1
      refine ⟨hb, Extends.refl _, hp, ?_⟩
      have := hcov1 p hpL
      rwa [locEqual_eq hpe] at this
  | none =>
      rw [hr1] at h
      simp [StateT.bind, StateT.pure, set, StateT.set, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hb, Extends.push _ _, hR _ _ hp (Extends.push _ _), fixedAt_push_size _ _⟩

/-- `fixedPairs` names, for each location, a variable fixed to it. -/
def FixedList (V : Array Variable) (L : List (rpair loc)) (xs : List Nat) : Prop :=
  Pointwise (fun p x => ∃ l, p = .One l ∧ fixedAt V x = some l) L xs

theorem fixedList_mono {a b : Array Variable} (he : Extends a b) :
    ∀ {L : List (rpair loc)} {xs : List Nat}, FixedList a L xs → FixedList b L xs
  | _, _, .nil => .nil
  | _, _, .cons ⟨l, h1, h2⟩ t => .cons ⟨l, h1, fixedAt_mono he h2⟩ (fixedList_mono he t)

theorem ht_fixedPairs : ∀ (L : List (rpair loc)) {Inv : Array Variable → Prop}, Mono Inv →
    HT Inv (fun xs V => Inv V ∧ FixedList V L xs) (fixedPairs L)
  | [], _, _ => ht_pure fun _ h => ⟨h, .nil⟩
  | p :: L, Inv, hR => by
      unfold fixedPairs
      rw [List.mapM_cons]
      cases p with
      | Twolong _ _ => exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false
      | One l =>
          refine ht_bind (ht_fixed hR l) fun x => ht_bind (ht_fixedPairs L (Inv := fun V =>
            Inv V ∧ fixedAt V x = some l) fun V V' h he => ⟨hR V V' h.1 he, fixedAt_mono he h.2⟩)
            fun xs => ht_pure fun V h => ⟨h.1.1, .cons ⟨l, rfl, h.1.2⟩ h.2⟩

theorem moveList_ok {srcs dsts : List Nat} {c : List XInstruction} (h : moveList srcs dsts = .ok c) :
    srcs.length = dsts.length ∧ ∀ ins ∈ c, ∃ s d, ins = .move s d ∧ s ∈ srcs ∧ d ∈ dsts := by
  unfold moveList at h
  by_cases hl : srcs.length = dsts.length
  · simp only [hl, beq_self_eq_true, ↓reduceIte] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨hl, fun ins hi => ?_⟩
    obtain ⟨⟨a, b⟩, hp, hi⟩ := List.mem_filterMap.mp hi
    split at hi
    · cases hi
    · cases hi
      exact ⟨a, b, rfl, (List.of_mem_zip hp).1, (List.of_mem_zip hp).2⟩
  · simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem moveList_single {s d : Nat} {c : List XInstruction} (h : moveList [s] [d] = .ok c) :
    (c = [] ∧ s = d) ∨ c = [.move s d] := by
  simp only [moveList, List.length_singleton, beq_self_eq_true, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
    List.filterMap_nil] at h
  by_cases hsd : s = d
  · subst hsd; simp at h; exact .inl ⟨h, rfl⟩
  · simp [hsd] at h; exact .inr h.symm

/-- The code a parallel move emits. -/
def ParShape (V : Array Variable) (srcs dsts : List Nat) (c : List XInstruction) : Prop :=
  (c = [] ∧ srcs = dsts) ∨ (∃ s d, c = [.move s d] ∧ srcs = [s] ∧ dsts = [d]) ∨
    ∃ it ft, c = [.parmove srcs dsts it ft] ∧ GoodIn V it ∧ GoodIn V ft ∧ srcs.length = dsts.length

theorem parShape_mono {a b : Array Variable} (he : Extends a b) {srcs dsts : List Nat}
    {c : List XInstruction} (h : ParShape a srcs dsts c) : ParShape b srcs dsts c := by
  rcases h with h | h | ⟨it, ft, h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨it, ft, h1, h2.mono he, h3.mono he, h4⟩)

theorem ht_parallel {Inv : Array Variable → Prop} (hR : Mono Inv) (srcs dsts : List Nat) :
    HT Inv (fun c V => Inv V ∧ ParShape V srcs dsts c) (parallel srcs dsts) := by
  unfold parallel
  by_cases hl : srcs.length = dsts.length
  · simp only [hl, beq_self_eq_true, ↓reduceIte]
    split
    · exact ht_pure fun V h => ⟨h, .inl ⟨rfl, rfl⟩⟩
    · rename_i s d
      exact ht_lift fun c hc V h => ⟨h, by
        rcases moveList_single hc with ⟨rfl, rfl⟩ | rfl
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨s, d, rfl, rfl, rfl⟩)⟩
    · refine ht_bind (ht_fresh hR _) fun it => ht_bind (ht_fresh (Inv := fun V => Inv V ∧ GoodIn V it)
        (fun V V' h he => ⟨hR V V' h.1 he, h.2.mono he⟩) _) fun ft => ht_pure fun V h =>
        ⟨h.1.1, .inr (.inr ⟨it, ft, rfl, h.1.2, h.2, hl⟩)⟩
  · have : (srcs.length == dsts.length) = false := by simpa using hl
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false

/-! ## The shape of built blocks -/

/-- `x` names a variable of `V` that is not fixed to an outgoing slot. -/
def NotOutV (V : Array Variable) (x : Nat) : Prop :=
  x < V.size ∧ ∀ d t, (V[x]?.getD { type := .Tint }).fixed ≠ some (.S .Outgoing d t)

theorem goodIn_notOut {V : Array Variable} {x : Nat} (h : GoodIn V x) : NotOutV V x :=
  ⟨h.1, fun d t => h.2 _ d t⟩

theorem notOut_mono {a b : Array Variable} (he : Extends a b) {x : Nat} (h : NotOutV a x) :
    NotOutV b x :=
  ⟨Nat.lt_of_lt_of_le h.1 he.1, by rw [he.2 x h.1]; exact h.2⟩

theorem notOut_of_fixed {V : Array Variable} {x : Nat} {l : loc} (h : fixedAt V x = some l)
    (hl : ∀ d t, l ≠ .S .Outgoing d t) : NotOutV V x :=
  ⟨fixedAt_lt h, fun d t => by rw [getD_fixed h]; exact fun e => hl d t (Option.some.inj e)⟩

theorem outB_of_notOut {f : XFunction} {x : Nat} (h : NotOutV f.variables x) : outB f x = false := by
  unfold outB variableInfo; split
  · next d t hx => exact absurd hx (h.2 d t)
  · rfl

theorem reg_of_goodIn {f : XFunction} {x : Nat} (h : GoodIn f.variables x) : registerNode f x = true := by
  unfold registerNode variableInfo; split
  · next sl d t hx => exact absurd hx (h.2 sl d t)
  · rfl

/-- The parallel-move side conditions `DefOK` asks for. -/
def ParOK (V : Array Variable) : XInstruction → Prop
  | .parmove srcs ds it ft => GoodIn V it ∧ GoodIn V ft ∧ srcs.length = ds.length
  | _ => True

/-- Not a call, uses no outgoing-slot variable, and defines only variables that are not
stack-fixed. -/
def Plain (V : Array Variable) (ins : XInstruction) : Prop :=
  ¬ CallLike ins ∧ (∀ v ∈ instructionUses ins, NotOutV V v) ∧ (∀ d ∈ instrDefs ins, GoodIn V d) ∧
    ParOK V ins

theorem plain_mono {a b : Array Variable} (he : Extends a b) {ins : XInstruction} (h : Plain a ins) :
    Plain b ins := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun v hv => notOut_mono he (h2 v hv), fun d hd => (h3 d hd).mono he, ?_⟩
  cases ins <;> simp only [ParOK] at h4 ⊢
  exact ⟨h4.1.mono he, h4.2.1.mono he, h4.2.2⟩

theorem plain_defOK {f : XFunction} {ins : XInstruction} (h : Plain f.variables ins) (P : Nat → Prop) :
    DefOK f ins P := by
  obtain ⟨hc, _, hd, hp⟩ := h
  cases ins <;> simp only [DefOK, instrDefs, ParOK, List.mem_singleton, forall_eq] at hd hp ⊢
  all_goals first
    | trivial
    | (intro h; rw [reg_of_goodIn hd] at h; cases h)
    | exact reg_of_goodIn hd
    | exact fun r hr => reg_of_goodIn (hd r hr)
    | exact ⟨reg_of_goodIn hp.1, reg_of_goodIn hp.2.1, hp.2.2,
        fun d h hr => (by rw [reg_of_goodIn (hd d h)] at hr; cases hr),
        fun d h _ _ _ => slotR_of_reg (reg_of_goodIn (hd d h))⟩

theorem plain_noOut {f : XFunction} {ins : XInstruction} (h : Plain f.variables ins) : NoOutUse f ins :=
  fun _ v hv => outB_of_notOut (h.2.1 v hv)

theorem defs_vars {ins : XInstruction} {v : Nat} (h : v ∈ instrDefs ins) : v ∈ instrVars ins := by
  cases ins <;> simp_all [instrDefs, instrVars]

/-- Parallel moves have as many sources as destinations. -/
def ParLen : XInstruction → Prop
  | .parmove srcs ds _ _ => srcs.length = ds.length
  | _ => True

/-- Not a call, and mentions only variables that are not stack-fixed. -/
def GoodI (V : Array Variable) (ins : XInstruction) : Prop :=
  ¬ CallLike ins ∧ (∀ v ∈ instrVars ins, GoodIn V v) ∧ ParLen ins

theorem goodI_plain {V : Array Variable} {ins : XInstruction} (h : GoodI V ins) : Plain V ins := by
  obtain ⟨hc, hv, hl⟩ := h
  refine ⟨hc, fun v hu => goodIn_notOut (hv v (TraceConflicts.uses_instrVars hu)),
    fun d hd => hv d (defs_vars hd), ?_⟩
  cases ins <;> simp only [ParOK] <;> try trivial
  simp only [ParLen] at hl
  exact ⟨hv _ (by simp [instrVars]), hv _ (by simp [instrVars]), hl⟩

/-- The variables a call passes its arguments in: each is fixed to a register or an outgoing slot,
and distinct ones have disjoint locations. -/
def ArgsOK (V : Array Variable) (locs : List Nat) : Prop :=
  (∀ x ∈ locs, ∃ l, fixedAt V x = some l ∧ ArgLoc l) ∧
    ∀ x ∈ locs, ∀ y ∈ locs, x ≠ y → ∀ a b, fixedAt V x = some a → fixedAt V y = some b → Loc.diff a b

theorem argsOK_mono {a b : Array Variable} (he : Extends a b) {locs : List Nat} (h : ArgsOK a locs) :
    ArgsOK b locs := by
  have back : ∀ x ∈ locs, ∀ l, fixedAt b x = some l → fixedAt a x = some l := by
    intro x hx l hl
    obtain ⟨l', hl', _⟩ := h.1 x hx
    rw [fixedAt_mono he hl'] at hl; cases hl; exact hl'
  refine ⟨fun x hx => ?_, fun x hx y hy hne p q hp hq => h.2 x hx y hy hne p q (back x hx p hp)
    (back y hy q hq)⟩
  obtain ⟨l, hl, ha⟩ := h.1 x hx
  exact ⟨l, fixedAt_mono he hl, ha⟩

theorem argsOK_of {V : Array Variable} : ∀ {L : List (rpair loc)} {xs : List Nat}, FixedList V L xs →
    L.Pairwise (fun p q => ∀ a b, p = .One a → q = .One b → Loc.diff a b) →
    (∀ p ∈ L, ∀ l, p = .One l → ArgLoc l) → ArgsOK V xs
  | _, _, .nil, _, _ => ⟨by simp, by simp⟩
  | p :: L, x :: xs, .cons ⟨l, hp, hx⟩ t, hpw, ha => by
      obtain ⟨h1, h2⟩ := argsOK_of t (List.pairwise_cons.1 hpw).2
        (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      have hhead : ∀ y ∈ xs, ∀ b, fixedAt V y = some b → Loc.diff l b := by
        intro y hy b hb
        obtain ⟨q, hq, l', hq', hy'⟩ := t.mem y hy
        rw [hy'] at hb; cases hb
        exact (List.pairwise_cons.1 hpw).1 q hq _ _ hp hq'
      refine ⟨fun y hy => ?_, fun y hy z hz hne a b ha' hb' => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨l, hx, ha p List.mem_cons_self l hp⟩
        · exact h1 y hy
      · rcases List.mem_cons.1 hy with rfl | hy' <;> rcases List.mem_cons.1 hz with rfl | hz'
        · exact absurd rfl hne
        · rw [hx] at ha'; cases ha'; exact hhead z hz' b hb'
        · rw [hx] at hb'; cases hb'; exact Loc.diff_sym _ _ (hhead y hy' a ha')
        · exact h2 y hy' z hz' hne a b ha' hb'

/-- A call or tail call passing exactly `locs`, through a target that is not an outgoing-slot
variable. -/
def CallI (cfg : Config.CompilerConfig) (V : Array Variable) : XInstruction → List Nat → Prop
  | .call sg tgt args res, locs => args = locs ∧ (∀ v ∈ targetUses tgt, NotOutV V v) ∧
      FixedList V (X86.Conventions1.loc_arguments cfg sg) locs ∧
      ∃ m, X86.Conventions1.loc_result sg = .One m ∧ res = [machineIndex m]
  | .tailcall sg tgt args, locs => args = locs ∧ (∀ v ∈ targetUses tgt, NotOutV V v) ∧
      FixedList V (X86.Conventions1.loc_arguments cfg sg) locs ∧
      ∀ v, tgt = .inl v → ∀ m, v ≠ machineIndex m
  | _, _ => False

theorem callI_mono {cfg : Config.CompilerConfig} {a b : Array Variable} (he : Extends a b)
    {c : XInstruction} {locs : List Nat} (h : CallI cfg a c locs) : CallI cfg b c locs := by
  cases c <;> simp only [CallI] at h ⊢
  · exact ⟨h.1, fun v hv => notOut_mono he (h.2.1 v hv), fixedList_mono he h.2.2.1, h.2.2.2⟩
  · exact ⟨h.1, fun v hv => notOut_mono he (h.2.1 v hv), fixedList_mono he h.2.2.1, h.2.2.2⟩

/-- The parallel move before a call: nothing (the arguments are already in place), one move, or
one parallel move, defining exactly the argument variables. -/
def MvOK (V : Array Variable) (mv : List XInstruction) (locs : List Nat) : Prop :=
  (mv = [] ∧ ∀ x ∈ locs, NotOutV V x) ∨ (∃ s x, mv = [.move s x] ∧ locs = [x] ∧ NotOutV V s) ∨
    ∃ srcs it ft, mv = [.parmove srcs locs it ft] ∧ (∀ v ∈ srcs, NotOutV V v) ∧ GoodIn V it ∧
      GoodIn V ft ∧ srcs.length = locs.length

theorem mvOK_mono {a b : Array Variable} (he : Extends a b) {mv : List XInstruction} {locs : List Nat}
    (h : MvOK a mv locs) : MvOK b mv locs := by
  rcases h with ⟨h1, h2⟩ | ⟨s, x, h1, h2, h3⟩ | ⟨srcs, it, ft, h1, h2, h3, h4, h5⟩
  · exact .inl ⟨h1, fun x hx => notOut_mono he (h2 x hx)⟩
  · exact .inr (.inl ⟨s, x, h1, h2, notOut_mono he h3⟩)
  · exact .inr (.inr ⟨srcs, it, ft, h1, fun v hv => notOut_mono he (h2 v hv), h3.mono he, h4.mono he, h5⟩)

/-- A block `buildXTL` emits: plain instructions, or plain instructions after a call whose
arguments a parallel move has just defined. -/
def BlockOK (cfg : Config.CompilerConfig) (V : Array Variable) (code : List XInstruction) : Prop :=
  (∀ ins ∈ code, Plain V ins) ∨
    ∃ mv c post locs, code = mv ++ c :: post ∧ CallI cfg V c locs ∧ ArgsOK V locs ∧ MvOK V mv locs ∧
      ∀ ins ∈ post, Plain V ins

theorem blockOK_mono {cfg : Config.CompilerConfig} {a b : Array Variable} (he : Extends a b) {code : List XInstruction}
    (h : BlockOK cfg a code) : BlockOK cfg b code := by
  rcases h with h | ⟨mv, c, post, locs, h1, h2, h3, h4, h5⟩
  · exact .inl fun ins hi => plain_mono he (h ins hi)
  · exact .inr ⟨mv, c, post, locs, h1, callI_mono he h2, argsOK_mono he h3, mvOK_mono he h4,
      fun ins hi => plain_mono he (h5 ins hi)⟩

theorem goodAll_of {f : XFunction} : ∀ {is : List XInstruction}, (∀ ins ∈ is, ∀ P, DefOK f ins P) →
    GoodAll f is
  | [], _ => trivial
  | i :: _, h => ⟨h i List.mem_cons_self _, goodAll_of fun ins hi => h ins (List.mem_cons_of_mem _ hi)⟩

theorem blockOK_slot {cfg : Config.CompilerConfig} {f : XFunction} {code : List XInstruction}
    (h : BlockOK cfg f.variables code) :
    SlotList f code ∧ ∀ ins ∈ code, NoOutUse f ins := by
  rcases h with hp | ⟨mv, c, post, locs, rfl, hc, ha, hm, hp⟩
  · exact ⟨⟨not_pend_of fun ins hi v hv => outB_of_notOut ((hp ins hi).2.1 v hv),
      goodAll_of fun ins hi => plain_defOK (hp ins hi)⟩, fun ins hi => plain_noOut (hp ins hi)⟩
  have hpost : ∀ v, ¬ Pend f post v := not_pend_of fun ins hi v hv => outB_of_notOut ((hp ins hi).2.1 v hv)
  have hgpost : GoodAll f post := goodAll_of fun ins hi => plain_defOK (hp ins hi)
  have hcl : CallLike c := by cases c <;> simp only [CallI] at hc <;> trivial
  -- Only the call's arguments are pending before it.
  have hcall : ∀ v, Pend f (c :: post) v → v ∈ locs ∧ outB f v = true := by
    intro v hv
    rcases hv with ⟨hv, _⟩ | ⟨hu, ho⟩
    · exact absurd hv (hpost v)
    · refine ⟨?_, ho⟩
      cases c <;> simp only [CallI] at hc
      all_goals
        obtain ⟨rfl, ht, -⟩ := hc
        simp only [instructionUses, List.mem_append] at hu
        rcases hu with hu | hu
        · exact hu
        · rw [outB_of_notOut (ht v hu)] at ho; cases ho
  have hcg : GoodAll f (c :: post) := ⟨by cases c <;> simp only [CallLike] at hcl <;> trivial, hgpost⟩
  have hcn : NoOutUse f c := fun hn => absurd hcl hn
  -- Stack-fixed argument variables are outgoing-slot variables with disjoint slots.
  have hout : ∀ d ∈ locs, registerNode f d = false → outB f d = true := by
    intro d hd hr
    obtain ⟨l, hl, hal⟩ := ha.1 d hd
    have hl' := (fixed_eq_fixedAt f d).trans hl
    cases l with
    | R r => unfold registerNode at hr; rw [hl'] at hr; cases hr
    | S sl o t => cases sl <;> simp only [ArgLoc] at hal; unfold outB; rw [hl']
  have hsep : ∀ d ∈ locs, ∀ d' ∈ locs, d ≠ d' → SlotR f d d' := by
    intro d hd d' hd' hne _ _ _ a b hx hy
    exact (locDisjoint_iff _ _).2 (ha.2 d hd d' hd' hne a b ((fixed_eq_fixedAt f d).symm.trans hx)
      ((fixed_eq_fixedAt f d').symm.trans hy))
  have hnou : ∀ ins ∈ c :: post, NoOutUse f ins := by
    intro ins hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hcn
    · exact plain_noOut (hp ins hi)
  rcases hm with ⟨rfl, hn⟩ | ⟨s, x, rfl, rfl, hs⟩ | ⟨srcs, it, ft, rfl, hs, hit, hft, hlen⟩
  · refine ⟨⟨fun v hv => ?_, hcg⟩, hnou⟩
    obtain ⟨h1, h2⟩ := hcall v hv
    rw [outB_of_notOut (hn v h1)] at h2; cases h2
  · simp only [List.singleton_append]
    refine ⟨⟨fun v hv => ?_, fun hr => ⟨hout x (by simp) hr, fun v hv => by
      simpa using (hcall v hv).1⟩, hcg⟩, fun ins hi => ?_⟩
    · rcases hv with ⟨hv, hd, _⟩ | ⟨hu, ho⟩
      · exact hd (by simpa [instrDefs] using (hcall v hv).1)
      · simp only [instructionUses, List.mem_singleton] at hu
        subst hu; rw [outB_of_notOut hs] at ho; cases ho
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact fun _ v hv => by
          simp only [instructionUses, List.mem_singleton] at hv; subst hv; exact outB_of_notOut hs
      · exact hnou ins hi
  · simp only [List.singleton_append]
    refine ⟨⟨fun v hv => ?_, ⟨reg_of_goodIn hit, reg_of_goodIn hft, hlen,
      fun d hd hr => ⟨hout d hd hr, fun v hv => (hcall v hv).1⟩, hsep⟩, hcg⟩, fun ins hi => ?_⟩
    · rcases hv with ⟨hv, hd, _⟩ | ⟨hu, ho⟩
      · exact hd (hcall v hv).1
      · rw [outB_of_notOut (hs v hu)] at ho; cases ho
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact fun _ v hv => outB_of_notOut (hs v hv)
      · exact hnou ins hi

/-! ## `makeBlock` -/

theorem plain_of_par {V : Array Variable} {srcs dsts : List Nat} {c : List XInstruction}
    (h : ParShape V srcs dsts c) (hs : ∀ v ∈ srcs, NotOutV V v) (hd : ∀ v ∈ dsts, GoodIn V v) :
    ∀ ins ∈ c, Plain V ins := by
  rcases h with ⟨rfl, _⟩ | ⟨s, d, rfl, rfl, rfl⟩ | ⟨it, ft, rfl, hit, hft, hl⟩ <;> intro ins hi <;>
    simp only [List.mem_singleton, List.not_mem_nil] at hi <;> subst hi
  · exact ⟨id, by simpa [instructionUses] using hs, by simpa [instrDefs] using hd, trivial⟩
  · exact ⟨id, hs, hd, hit, hft, hl⟩

theorem mvOK_of_par {V : Array Variable} {srcs locs : List Nat} {c : List XInstruction}
    (h : ParShape V srcs locs c) (hs : ∀ v ∈ srcs, NotOutV V v) : MvOK V c locs := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl, rfl⟩ | ⟨it, ft, rfl, hit, hft, hl⟩
  · exact .inl ⟨rfl, hs⟩
  · exact .inr (.inl ⟨s, d, rfl, rfl, hs s (by simp)⟩)
  · exact .inr (.inr ⟨srcs, it, ft, rfl, hs, hit, hft, hl⟩)

theorem moves_plain {V : Array Variable} {srcs dsts : List Nat} {c : List XInstruction}
    (h : moveList srcs dsts = .ok c) (hs : ∀ v ∈ srcs, GoodIn V v) (hd : ∀ v ∈ dsts, GoodIn V v) :
    ∀ ins ∈ c, Plain V ins := by
  intro ins hi
  obtain ⟨s, d, rfl, h1, h2⟩ := (moveList_ok h).2 ins hi
  exact ⟨id, by simpa [instructionUses] using goodIn_notOut (hs s h1),
    by simpa [instrDefs] using hd d h2, trivial⟩

theorem ht_moves {Inv : Array Variable → Prop} {srcs dsts : List Nat}
    (hs : ∀ V, Inv V → ∀ v ∈ srcs, GoodIn V v) (hd : ∀ V, Inv V → ∀ v ∈ dsts, GoodIn V v) :
    HT Inv (fun c V => Inv V ∧ ∀ ins ∈ c, Plain V ins) (monadLift (moveList srcs dsts)) :=
  ht_lift fun _ hc V h => ⟨h, moves_plain hc (hs V h) (hd V h)⟩

theorem plain_branch (V : Array Variable) (s : RTL.node) : Plain V (.branch s) :=
  ⟨id, by simp [instructionUses], by simp [instrDefs], trivial⟩

theorem argsOK_args {V : Array Variable} {cfg : Config.CompilerConfig} {sg : signature}
    {locs : List Nat} (h : FixedList V (X86.Conventions1.loc_arguments cfg sg) locs) : ArgsOK V locs :=
  argsOK_of h (loc_arguments_disjoint cfg sg).2 fun p hp l hl => by
    obtain ⟨l', rfl, h'⟩ := loc_arguments_argLoc cfg sg p hp
    cases hl; exact h'

theorem resultLocation_eq' (sign : signature) :
    ∃ m, X86.Conventions1.loc_result sign = .One m ∧ resultLocation sign = pure (machineIndex m) := by
  unfold resultLocation
  simp only [X86.Conventions1.loc_result, X86_64.Archi.ptr64, ↓reduceIte,
    X86.Conventions1.loc_result_64]
  cases proj_sig_res sign <;> exact ⟨_, rfl, rfl⟩

theorem blockOK_call {cfg : Config.CompilerConfig} {V : Array Variable} {c1 c2 : List XInstruction} {ins : XInstruction}
    {locs : List Nat} (hc : CallI cfg V ins locs) (ha : ArgsOK V locs) (hm : MvOK V c1 locs)
    (hp : ∀ i ∈ c2, Plain V i) : BlockOK cfg V (c1 ++ [ins] ++ c2) :=
  .inr ⟨c1, ins, c2, locs, by simp, hc, ha, hm, hp⟩

theorem ht_makeBlock (cfg : Config.CompilerConfig) (sg : signature) (types : RTLtyping.regenv)
    (ranges : RangeState) (info : RangeInfo) (ins : RTL.instruction) (V0 : Array Variable)
    (huse : ∀ r, GoodIn V0 (rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)))
    (hdef : ∀ r, GoodIn V0 (rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)))
    (hm : ∀ m, GoodIn V0 (machineIndex m))
    (hroot : ∀ r, info.before.contains (regKey r) = true →
      ∀ m, rangeRoot ranges.parents ((info.before[regKey r]?).getD 0) ≠ machineIndex m) :
    HT (Extends V0) (fun code V => BlockOK cfg V code) (makeBlock cfg sg types ranges info ins) := by
  have hR : Mono (Extends V0) := fun _ _ h he => h.trans he
  have gu : ∀ V, Extends V0 V → ∀ r, GoodIn V (rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) :=
    fun V hV r => (huse r).mono hV
  have gd : ∀ V, Extends V0 V → ∀ r,
      GoodIn V (rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)) :=
    fun V hV r => (hdef r).mono hV
  have gm : ∀ V, Extends V0 V → ∀ m, GoodIn V (machineIndex m) := fun V hV m => (hm m).mono hV
  have gus : ∀ V, Extends V0 V → ∀ (rs : List Registers.reg), ∀ v ∈ rs.map (fun r =>
      rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)), GoodIn V v := by
    intro V hV rs v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hv
    exact gu V hV r
  unfold makeBlock
  split
  all_goals
    dsimp only
    split
    rotate_left
    · exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false
  case h_1.isTrue => exact ht_pure fun V _ => .inl (by simpa using plain_branch V _)
  case h_2.isTrue =>
    refine ht_bind (ht_moves (Inv := Extends V0) (fun V hV v hv => ?_) (fun V hV v hv => ?_)) fun c =>
      ht_pure fun V h => .inl fun i hi => ?_
    · simp only [List.mem_singleton] at hv; subst hv; exact gu V hV _
    · simp only [List.mem_singleton] at hv; subst hv; exact gd V hV _
    · simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact h.2 i hi
      · exact plain_branch V _
  case h_4.isTrue =>
    exact ht_pure fun V hV => .inl fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨id, fun v hv => goodIn_notOut (gus V hV _ v hv), by simpa [instrDefs] using gd V hV _,
          trivial⟩
      · exact plain_branch V _
  case h_5.isTrue =>
    exact ht_pure fun V hV => .inl fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · refine ⟨id, fun v hv => ?_, by simp [instrDefs], trivial⟩
        simp only [instructionUses, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact goodIn_notOut (gu V hV _)
        · exact goodIn_notOut (gus V hV _ v hv)
      · exact plain_branch V _
  case h_9.isTrue =>
    exact ht_pure fun V hV => .inl fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      exact ⟨id, fun v hv => goodIn_notOut (gus V hV _ v hv), by simp [instrDefs], trivial⟩
  case h_10.isTrue =>
    exact ht_pure fun V hV => .inl fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      exact ⟨id, by simpa [instructionUses] using goodIn_notOut (gu V hV _), by simp [instrDefs], trivial⟩
  case h_11.isTrue =>
    exact ht_pure fun V hV => .inl fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      exact ⟨id, by simp [instructionUses], by simp [instrDefs], trivial⟩
  case h_12.isTrue =>
    obtain ⟨m, hm'⟩ := resultLocation_eq sg
    rw [hm', pure_bind]
    refine ht_bind (ht_parallel hR _ _) fun c => ht_pure fun V h => .inl fun i hi => ?_
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · refine plain_of_par h.2 (fun v hv => ?_) (fun v hv => ?_) i hi <;>
        simp only [List.mem_singleton] at hv <;> subst hv
      · exact goodIn_notOut (gu V h.1 _)
      · exact gm V h.1 m
    · exact ⟨id, by simpa [instructionUses] using goodIn_notOut (gm V h.1 m), by simp [instrDefs],
        trivial⟩
  case h_6.isTrue =>
    rename_i sg' callee args dst succ _
    obtain ⟨m, hlr, hm'⟩ := resultLocation_eq' sg'
    refine ht_bind (ht_fixedPairs _ hR) fun locs => ?_
    rw [hm', pure_bind]
    refine ht_bind (ht_parallel (Inv := fun V => Extends V0 V ∧ FixedList V _ locs)
      (fun V V' h he => ⟨h.1.trans he, fixedList_mono he h.2⟩) _ _) fun c1 => ?_
    refine ht_bind (ht_parallel (Inv := fun V => (Extends V0 V ∧ FixedList V _ locs) ∧
      ParShape V _ locs c1) (fun V V' h he => ⟨⟨h.1.1.trans he, fixedList_mono he h.1.2⟩,
        parShape_mono he h.2⟩) _ _) fun c2 => ?_
    refine ht_pure fun V h => ?_
    rw [List.append_assoc]
    refine blockOK_call ⟨rfl, fun v hv => ?_, h.1.1.2, m, hlr, rfl⟩ (argsOK_args h.1.1.2)
      (mvOK_of_par h.1.2 (fun v hv => goodIn_notOut (gus V h.1.1.1 _ v hv))) fun i hi => ?_
    · cases callee <;> simp only [targetUses, List.mem_singleton, List.not_mem_nil] at hv
      subst hv; exact goodIn_notOut (gu V h.1.1.1 _)
    · simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · refine plain_of_par h.2 (fun v hv => ?_) (fun v hv => ?_) i hi <;>
          simp only [List.mem_singleton] at hv <;> subst hv
        · exact goodIn_notOut (gm V h.1.1.1 m)
        · exact gd V h.1.1.1 _
      · exact plain_branch V _
  case h_7.isTrue =>
    rename_i sg' callee args hchk
    refine ht_bind (ht_fixedPairs _ hR) fun locs => ?_
    refine ht_bind (ht_parallel (Inv := fun V => Extends V0 V ∧ FixedList V _ locs)
      (fun V V' h he => ⟨h.1.trans he, fixedList_mono he h.2⟩) _ _) fun c1 => ?_
    refine ht_pure fun V h => ?_
    rw [← List.append_nil (c1 ++ _)]
    refine blockOK_call ⟨rfl, fun v hv => ?_, h.1.2, fun v hv m => ?_⟩ (argsOK_args h.1.2)
      (mvOK_of_par h.2 (fun v hv => goodIn_notOut (gus V h.1.1 _ v hv))) fun i hi => by cases hi
    · cases callee <;> simp only [targetUses, List.mem_singleton, List.not_mem_nil] at hv
      subst hv; exact goodIn_notOut (gu V h.1.1 _)
    · cases callee with
      | inr _ => cases hv
      | inl r =>
          cases hv
          refine hroot r ?_ m
          simp only [RTL.instr_uses, List.all_cons, Bool.and_eq_true] at hchk
          exact hchk.1.1
  case h_8.isTrue =>
    rename_i e args res succ _
    have hp := params_of_map_builtin_args
      (fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) args
    have hr := params_of_map_builtin_res
      (fun r => rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)) res
    have c2 := (constrainBuiltinArgs_spec (args.map (map_builtin_arg
      fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0))) (builtinConstraints e).1).2
    have r2 := (constrainBuiltinResult_spec (map_builtin_res
      (fun r => rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)) res)
      (builtinConstraints e).2).2
    have ga : ∀ V, Extends V0 V → ∀ v ∈ params_of_builtin_args (args.map (map_builtin_arg
        fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0))), GoodIn V v := by
      intro V hV v hv; rw [hp] at hv
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hv
      exact gu V hV r
    have gr : ∀ V, Extends V0 V → ∀ v ∈ params_of_builtin_res (map_builtin_res
        (fun r => rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)) res), GoodIn V v := by
      intro V hV v hv; rw [hr] at hv
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hv
      exact gd V hV r
    have gca := fun V hV v hv => (c2 v hv).elim (ga V hV v) fun ⟨m, e⟩ => e ▸ gm V hV m
    have gcr := fun V hV v hv => (r2 v hv).elim (gr V hV v) fun ⟨m, e⟩ => e ▸ gm V hV m
    refine ht_bind (ht_moves (Inv := Extends V0) ga gca) fun c1 => ?_
    refine ht_bind (ht_moves (Inv := fun V => Extends V0 V ∧ ∀ i ∈ c1, Plain V i)
      (fun V h => gcr V h.1) (fun V h => gr V h.1)) fun c2 => ?_
    refine ht_pure fun V h => .inl fun i hi => ?_
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with ((hi | rfl) | hi) | rfl
    · exact h.1.2 i hi
    · exact ⟨id, fun v hv => goodIn_notOut (gca V h.1.1 v hv), gcr V h.1.1, trivial⟩
    · exact h.2 i hi
    · exact plain_branch V _
  case h_3.isTrue =>
    rename_i op args dst succ _ _
    generalize operationConstraints op = oc
    obtain ⟨ac, rc⟩ := oc
    dsimp only
    have hc := constrainRegisters_spec (args.map fun r =>
      rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) ac
    have gc : ∀ V, Extends V0 V → ∀ v ∈ constrainRegisters (args.map fun r =>
        rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) ac, GoodIn V v :=
      fun V hV v hv => (hc.2 v hv).elim (gus V hV args v) fun ⟨m, e⟩ => e ▸ gm V hV m
    have gcr : ∀ V, Extends V0 V → GoodIn V ((rc.map machineIndex).getD
        (rangeRoot ranges.parents ((info.definitions[regKey dst]?).getD 0))) := by
      intro V hV
      cases rc with
      | none => exact gd V hV dst
      | some m => exact gm V hV m
    have K : ∀ (aa : List Nat) (ar : Nat) (Inv : Array Variable → Prop), (∀ V, Inv V → Extends V0 V) →
        (∀ V, Inv V → ∀ v ∈ aa, GoodIn V v) → (∀ V, Inv V → GoodIn V ar) →
        HT Inv (fun code V => BlockOK cfg V code) (do
          let a ← (liftM (moveList (args.map fun r =>
            rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) aa) : BuildM _)
          let b ← (liftM (moveList [ar]
            [rangeRoot ranges.parents ((info.definitions[regKey dst]?).getD 0)]) : BuildM _)
          pure (a ++ [XInstruction.op op aa ar] ++ b ++ [XInstruction.branch succ])) := by
      intro aa ar Inv hI ha har
      refine ht_bind (ht_moves (Inv := Inv) (fun V h => gus V (hI V h) args) ha) fun c1 => ?_
      refine ht_bind (ht_moves (Inv := fun V => Inv V ∧ ∀ i ∈ c1, Plain V i)
        (fun V h v hv => ?_) (fun V h v hv => ?_)) fun c2 => ?_
      · simp only [List.mem_singleton] at hv; subst hv; exact har V h.1
      · simp only [List.mem_singleton] at hv; subst hv; exact gd V (hI V h.1) dst
      refine ht_pure fun V h => .inl fun i hi => ?_
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | rfl) | hi) | rfl
      · exact h.1.2 i hi
      · exact ⟨id, fun v hv => goodIn_notOut (ha V h.1.1 v hv), by simpa [instrDefs] using har V h.1.1,
          trivial⟩
      · exact h.2 i hi
      · exact plain_branch V _
    split
    · refine ht_bind (ht_fresh hR _) fun t => ?_
      rw [pure_bind]
      exact K _ t (fun V => Extends V0 V ∧ GoodIn V t) (fun V h => h.1) (fun V h v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact h.2
        · exact gc V h.1 v (List.mem_of_mem_tail hv)) fun V h => h.2
    · rw [pure_bind]
      exact K _ _ (Extends V0) (fun V h => h) gc gcr

/-! ## `buildXTL` -/

theorem splitLiveRanges_facts {src : RTL.function} {types : RTLtyping.regenv}
    {r : RangeState × IndexMap × Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges src types = .ok r) : ∃ indices, SplitFacts src r.2.2 indices r.1 r.2.1 := by
  unfold splitLiveRanges at h
  dsimp only at h
  split at h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨_, splitRanges_spec ..⟩
    · cases h
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem mem_modify {α : Type} {a : Array α} {i : Nat} {g : α → α} {b : α} (h : b ∈ (a.modify i g).toList) :
    b ∈ a.toList ∨ ∃ b0 ∈ a.toList, b = g b0 := by
  rw [Array.toList_modify] at h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  rw [List.getElem_modify]
  have hk' : k < a.toList.length := by simpa using hk
  split
  · exact .inr ⟨_, List.getElem_mem hk', rfl⟩
  · exact .inl (List.getElem_mem hk')

theorem notOut_params {V : Array Variable} {cfg : Config.CompilerConfig} {sg : signature}
    {locs : List Nat} (h : FixedList V (Conventions.loc_parameters cfg sg) locs) :
    ∀ x ∈ locs, NotOutV V x := by
  intro x hx
  obtain ⟨p, hp, l, rfl, hl⟩ := h.mem x hx
  simp only [Conventions.loc_parameters, List.mem_map] at hp
  obtain ⟨q, _, hq⟩ := hp
  cases q with
  | Twolong _ _ => cases hq
  | One l0 =>
      simp only [map_rpair, rpair.One.injEq] at hq
      subst hq
      refine notOut_of_fixed hl fun d t he => ?_
      unfold Conventions.parameter_of_argument at he
      split at he <;> simp_all

/-- A used register's range root is a range variable, not a machine variable. -/
theorem root_not_machine {src : RTL.function} {types : RTLtyping.regenv} {R : RangeState}
    {P : IndexMap} {I : Array (RTL.node × RTL.instruction)}
    (hr : splitLiveRanges src types = .ok (R, P, I)) (hok : RangeOK R) (i : Nat)
    (r : Registers.reg) (hc : (entryOf R i).before.contains (regKey r) = true) (m : mreg) :
    rangeRoot R.parents (((entryOf R i).before[regKey r]?).getD 0) ≠ machineIndex m := by
  obtain ⟨owner, ho, -⟩ := RangeOrigins.splitLiveRanges_owned hr
  obtain ⟨k, hk⟩ : ∃ k, (entryOf R i).before[regKey r]? = some k :=
    Option.isSome_iff_exists.1 (by rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hc)
  rw [hk, Option.getD_some]
  have hown : owner k = some (regKey r) := (ho.entries i).1 _ _ hk
  have hroot := RangeOrigins.owner_rangeRoot ho k
  have hlt : rangeRoot R.parents k < R.variables.size :=
    rangeRoot_lt hok ((hok.entryOf i).1 _ _ hk)
  intro heq
  obtain ⟨v, hv⟩ : ∃ v, R.variables[rangeRoot R.parents k]? = some v :=
    ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hfix := ho.unfixed _ _ v (hroot.trans hown) hv
  have hm := fixedAt_ext (splitLiveRanges_ext hr) (machineIndex m)
  rw [fixedAt_initialVars, all_mregs_machineIndex, ← heq] at hm
  unfold fixedAt at hm
  rw [hv] at hm
  simp [hfix] at hm

theorem buildXTL_blockOK {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    ∀ b ∈ f.blocks.toList, BlockOK cfg f.variables b.instructions := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨indices, hfacts⟩ := splitLiveRanges_facts hr
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h hfacts
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  let Inv : Array XBlock → Array Variable → Prop := fun bs V =>
    Extends R.variables V ∧ ∀ b ∈ bs.toList, BlockOK cfg V b.instructions
  have hInv : ∀ bs, Mono (Inv bs) := fun bs V V' h he =>
    ⟨h.1.trans he, fun b hb => blockOK_mono he (h.2 b hb)⟩
  refine ((?_ : HT (Inv #[]) (fun bs V => ∀ b ∈ bs.toList, BlockOK cfg V b.instructions) _) _
    (binv_init hV) ⟨Extends.refl _, by simp⟩ _ _ hx).2.2
  refine ht_bind (Q1 := Inv) ?_ fun bs => ?_
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ht_forIn' Inv _ _ _ fun i _ bs => ?_
    refine ht_bind (ht_mono (ht_frame (F := Inv bs) (ht_makeBlock cfg src.fn_sig types R _ _ R.variables
      (fun r => hfacts.ok.root_good (hfacts.ok.entryOf i).1 _)
      (fun r => hfacts.ok.root_good (hfacts.ok.entryOf i).2.2.2 _) hfacts.ok.machine_good
      (fun r hc m => root_not_machine hr hfacts.ok i r hc m)) (hInv bs))
      (fun V h => ⟨h.1, h⟩) (fun _ _ h => h)) fun code => ht_pure fun V h => ⟨h.2.1, fun b hb => ?_⟩
    simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact h.2.2 b hb
    · exact h.1
  · split
    · refine ht_bind (ht_fixedPairs _ (hInv bs)) fun locs => ?_
      refine ht_bind (ht_parallel (Inv := fun V => Inv bs V ∧ FixedList V _ locs)
        (fun V V' h he => ⟨hInv bs V V' h.1 he, fixedList_mono he h.2⟩) _ _) fun code => ?_
      refine ht_pure fun V h b hb => ?_
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · rcases mem_modify hb with hb | ⟨b0, hb0, rfl⟩
        · exact h.1.1.2 b hb
        · exact h.1.1.2 b0 hb0
      · refine .inl fun i hi => ?_
        simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · refine plain_of_par h.2 (notOut_params h.1.2) (fun v hv => ?_) i hi
          obtain ⟨r, _, rfl⟩ := List.mem_map.1 hv
          exact (hfacts.ok.root_good hfacts.params_bound _).mono h.1.1.1
        · exact plain_branch V _
    · exact ht_throw _

/-- Every block `buildXTL` emits meets `SlotList`, and only its calls use outgoing-slot variables. -/
theorem buildXTL_slot {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    ∀ b ∈ f.blocks.toList, SlotList f b.instructions ∧ ∀ ins ∈ b.instructions, NoOutUse f ins :=
  fun b hb => blockOK_slot (buildXTL_blockOK h b hb)

/-! ## The final round -/

open BudgetAnnotation in
theorem trace_initial {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∃ types, buildXTL cfg source types = .ok t.initial := by
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · obtain ⟨_, hty, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hty
    subst hty
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨initial, hinit, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨_, hinit⟩
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

open BudgetAnnotation TraceConflicts in
/-- Every block of the final round's function meets `SlotList`. -/
theorem trace_slotList {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∀ b ∈ t.function.blocks.toList, SlotList t.function b.instructions := by
  obtain ⟨types, hb⟩ := trace_initial h
  have hd := dce_slot t.initialLiveness (buildXTL_slot hb)
  rcases (trace_final h).1 with he | ⟨sp, rd, n, hs⟩
  · rw [he]; exact hd
  · exact insertSpills_slot hd hs

end CompCert4Lean.Allocator.Complete.SlotBuild

namespace CompCert4Lean.Allocator.Complete.SlotSeparation
open CompCert4Lean.Allocator.Complete ColoringProper InterferenceSound BudgetAnnotation

/-- Every block of the final round's XTL satisfies `SlotBlocks`. -/
theorem trace_slotBlocks {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    SlotBlocks t.function :=
  slotBlocks_of _ fun _ b hb =>
    SlotBuild.trace_slotList h b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))

/-- Interfering stack-fixed variables of the final round have disjoint slots. -/
theorem trace_slotEdgesSeparated {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function :=
  trace_slotEdgesSeparated_of h (trace_slotBlocks h)

end CompCert4Lean.Allocator.Complete.SlotSeparation

namespace CompCert4Lean.Allocator.Complete.TraceConflicts
open CompCert4Lean.Allocator.Complete ColoringProper ColoringSound InterferenceSound LivenessSound
open BudgetAnnotation SlotSeparation
open Common.AST Backend.Locations X86.Machregs

/-- The final coloring is proper, keeps machine registers in place and colors every fixed variable
(including slot-fixed ones) to its location. -/
theorem trace_coloring {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    t.coloring.locations.size = t.function.variables.size ∧
      Proper (buildInterference cfg t.function t.liveness) t.coloring ∧ FixedColored t.coloring ∧
      FixedKept t.function t.coloring :=
  trace_coloring_of h (trace_slotEdgesSeparated h)

/-- At every instruction of the final round, each required conflict holds in the coloring. -/
theorem trace_conflicts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) (pre : List XInstruction)
    (ins : XInstruction) (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post) :
    ∀ p ∈ requiredEdges cfg ins (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})),
      ∀ y ∈ p.2, p.1 ≠ y → Loc.diff (locOf t.coloring p.1) (locOf t.coloring y) :=
  trace_conflicts_of h (trace_slotEdgesSeparated h) i b hb pre ins post hsplit

/-- The kill case: nothing live across an instruction sits in a register it destroys. -/
theorem trace_killed {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) (pre : List XInstruction)
    (ins : XInstruction) (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post)
    (m : mreg) (S : IndexSet)
    (hm : (machineIndex m, S) ∈
      requiredEdges cfg ins (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})))
    (x : Nat) (hx : x ∈ S) (hne : machineIndex m ≠ x) :
    Loc.diff (.R m) (locOf t.coloring x) :=
  trace_killed_of h (trace_slotEdgesSeparated h) i b hb pre ins post hsplit m S hm x hx hne

/-- Entry-live variables avoid the registers destroyed at function entry. -/
theorem trace_entry {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (m : mreg) (hm : m ∈ destroyed_at_function_entry) (x : Nat)
    (hx : x ∈ t.liveness.before[t.function.entry]?.getD {}) (hne : machineIndex m ≠ x) :
    Loc.diff (.R m) (locOf t.coloring x) :=
  trace_entry_of h (trace_slotEdgesSeparated h) m hm x hx hne

end CompCert4Lean.Allocator.Complete.TraceConflicts
