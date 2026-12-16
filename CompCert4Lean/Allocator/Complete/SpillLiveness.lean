import CompCert4Lean.Allocator.Complete.SpillShape
import CompCert4Lean.Allocator.Complete.LivenessRounds
import CompCert4Lean.Allocator.Complete.SlotSeparation
import CompCert4Lean.Allocator.Complete.TraceConflicts

/-!
# Spill rounds and dead-code elimination do not make original variables live

`trace_live_original`: in the final round, an original variable (one of the XTL function
`buildXTL` built) that is live at a block boundary is live there in the first liveness analysis,
the one dead-code elimination used.

The proof gives a post-fixpoint for the final function: the first liveness plus every fresh
variable. A post-fixpoint bounds the computed liveness (`analyzeLiveness_least`). Each rewritten
instruction only reads what the original instruction read, plus fresh temporaries, and kills at
least what it killed (`GK`). Dead-code elimination drops only instructions whose definitions are
dead.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.SpillLiveness

open Common.AST Backend.Locations
open CompCert4Lean.Allocator.Complete LivenessSound SpillShape

/-! ## Kills and uses -/

/-- The variables an instruction removes from the live set (at least). -/
def LKill : XInstruction → Nat → Prop
  | .move _ d | .reload _ d | .spill _ d => fun x => x = d
  | .parmove _ ds _ _ => fun x => x ∈ ds
  | .op _ _ d | .load _ _ _ d => fun x => x = d
  | .store .. => fun _ => False
  | .call _ _ _ rs => fun x => x ∈ rs
  | .tailcall .. | .ret _ => fun _ => True
  | .builtin _ _ res => fun x => x ∈ params_of_builtin_res res
  | .branch _ | .cond .. | .jumptable .. => fun _ => False

/-- The variables an instruction can add to the live set. -/
def LUse : XInstruction → Nat → Prop
  | .builtin (.EF_debug ..) _ _ => fun _ => False
  | ins => fun x => x ∈ instructionUses ins

theorem mem_iff_contains' {S : IndexSet} {x : Nat} : S.contains x = true ↔ x ∈ S :=
  Std.TreeSet.contains_iff_mem

theorem liveBefore_upper (f : XFunction) (ins : XInstruction) (S : IndexSet) (x : Nat)
    (h : x ∈ liveBefore f ins S) : (x ∈ S ∧ ¬ LKill ins x) ∨ LUse ins x := by
  cases ins with
  | builtin e args res =>
      cases e <;>
        simp only [liveBefore, mem_addUses, mem_setRemove, LKill, LUse, instructionUses] at h ⊢ <;>
        grind
  | move s d | reload s d | spill s d =>
      simp only [liveBefore] at h
      split at h
      · simp only [mem_insert', mem_erase'] at h
        simp only [LKill, LUse, instructionUses, List.mem_singleton]
        grind
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        refine .inl ⟨h, fun hx => ?_⟩
        simp only [LKill] at hx
        subst hx
        have := mem_iff_contains'.2 h
        rw [hc.1] at this; cases this
  | op _ args d | load _ _ args d =>
      simp only [liveBefore] at h
      split at h
      · simp only [mem_addUses, mem_erase'] at h
        simp only [LKill, LUse, instructionUses]
        grind
      · rename_i hc
        refine .inl ⟨h, fun hx => ?_⟩
        simp only [LKill] at hx
        subst hx
        exact hc (mem_iff_contains'.2 h)
  | parmove ss ds _ _ =>
      simp only [liveBefore, mem_addUses, mem_setRemove, LKill, LUse, instructionUses] at h ⊢
      grind
  | store _ _ args src =>
      simp only [liveBefore, mem_addUses, mem_insert', LKill, LUse, instructionUses,
        List.mem_cons] at h ⊢
      grind
  | call _ tgt args rs =>
      simp only [liveBefore, mem_addUses, mem_setRemove, LKill, LUse, instructionUses] at h ⊢
      grind
  | tailcall _ tgt args =>
      simp only [liveBefore, mem_setOfList, LKill, LUse, instructionUses] at h ⊢
      grind
  | ret args =>
      simp only [liveBefore, mem_setOfList, LKill, LUse, instructionUses] at h ⊢
      grind
  | branch _ =>
      simp only [liveBefore, LKill] at h ⊢
      grind
  | cond _ args _ _ =>
      simp only [liveBefore, mem_addUses, LKill, LUse, instructionUses] at h ⊢
      grind
  | jumptable a _ =>
      simp only [liveBefore, mem_insert', LKill, LUse, instructionUses, List.mem_singleton] at h ⊢
      grind

/-! ## Kill/use bounds of emitted code -/

/-- Below `V`, the code `seg` reads at most `U` and kills at least `D`, in every function. -/
def GK (V : Nat) (D U : Nat → Prop) (seg : List XInstruction) : Prop :=
  ∀ (f : XFunction) (S : IndexSet) (x : Nat), x ∈ seg.foldr (liveBefore f) S → x < V →
    (x ∈ S ∧ ¬ D x) ∨ U x

theorem GK.nil (V : Nat) : GK V (fun _ => False) (fun _ => False) [] :=
  fun _ _ _ h _ => .inl ⟨h, id⟩

theorem GK.single (V : Nat) (ins : XInstruction) : GK V (LKill ins) (LUse ins) [ins] :=
  fun f S x h _ => liveBefore_upper f ins S x h

theorem GK.append {V : Nat} {D1 U1 D2 U2 : Nat → Prop} {s1 s2 : List XInstruction}
    (h1 : GK V D1 U1 s1) (h2 : GK V D2 U2 s2) :
    GK V (fun x => D1 x ∨ D2 x) (fun x => U1 x ∨ (U2 x ∧ ¬ D1 x)) (s1 ++ s2) := by
  intro f S x hx hV
  rw [List.foldr_append] at hx
  rcases h1 f _ x hx hV with ⟨hx, hd1⟩ | hu
  · rcases h2 f S x hx hV with ⟨hx, hd2⟩ | hu
    · exact .inl ⟨hx, by grind⟩
    · exact .inr (.inr ⟨hu, hd1⟩)
  · exact .inr (.inl hu)

theorem GK.mono {V : Nat} {D U D' U' : Nat → Prop} {s : List XInstruction} (h : GK V D U s)
    (hD : ∀ x < V, D' x → D x) (hU : ∀ x < V, U x → U' x) : GK V D' U' s := by
  intro f S x hx hV
  rcases h f S x hx hV with ⟨hx, hd⟩ | hu
  · exact .inl ⟨hx, fun h => hd (hD x hV h)⟩
  · exact .inr (hU x hV hu)


/-! ## Tracking the code a spilled instruction emits -/

/-- Fresh variables start at `V`; equation temporaries are fresh or allowed. -/
def Inv (V : Nat) (allow : Nat → Prop) (s : SpillState) : Prop :=
  V ≤ s.variables.size ∧ ∀ e ∈ s.equations, V ≤ e.temporary ∨ allow e.temporary

/-- The code emitted after `C` kills at least `D` and reads at most `U`. -/
def Track (V : Nat) (allow : Nat → Prop) (C : List XInstruction) (D U : Nat → Prop)
    (s : SpillState) : Prop :=
  Inv V allow s ∧ ∃ seg, s.code.toList = C ++ seg ∧ GK V D U seg

theorem Track.mono {V : Nat} {allow allow' : Nat → Prop} {C : List XInstruction}
    {D U D' U' : Nat → Prop} {s : SpillState} (h : Track V allow C D U s)
    (ha : ∀ t, allow t → allow' t) (hD : ∀ x < V, D' x → D x) (hU : ∀ x < V, U x → U' x) :
    Track V allow' C D' U' s :=
  ⟨⟨h.1.1, fun e he => (h.1.2 e he).imp id (ha _)⟩,
    let ⟨seg, hs, hg⟩ := h.2; ⟨seg, hs, hg.mono hD hU⟩⟩

theorem Track.start {V : Nat} {allow : Nat → Prop} {s : SpillState} (h : Inv V allow s) :
    Track V allow s.code.toList (fun _ => False) (fun _ => False) s :=
  ⟨h, [], by simp, GK.nil V⟩

variable {V : Nat} {allow : Nat → Prop} {C : List XInstruction} {D U : Nat → Prop}

theorem emit_track (ins : XInstruction) :
    SOutcome spillErrors (Track V allow C D U)
      (fun _ => Track V allow C (fun x => D x ∨ LKill ins x) (fun x => U x ∨ (LUse ins x ∧ ¬ D x)))
      (emitSpill ins) := by
  intro s ⟨hi, seg, hs, hg⟩
  refine ⟨hi, seg ++ [ins], ?_, hg.append (GK.single V ins)⟩
  show (s.code.push ins).toList = _
  simp [hs]

theorem kill_track (value : Nat) :
    SOutcome spillErrors (Track V allow C D U)
      (fun _ => Track V (fun t => allow t ∧ t ≠ value) C D U) (killValue value) := by
  intro s ⟨hi, hc⟩
  refine ⟨⟨hi.1, fun e he => ?_⟩, hc⟩
  simp only [killValue, killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  exact (hi.2 e he.1).imp id fun h => ⟨h, he.2.2⟩

theorem kill_track' (value : Nat) :
    SOutcome spillErrors (Track V allow C D U) (fun _ => Track V allow C D U) (killValue value) :=
  SOutcome.mono (kill_track value) (fun _ h => h) (fun _ h => h)
    fun _ _ h => h.mono (fun _ h => h.1) (fun _ _ h => h) (fun _ _ h => h)

theorem remember_track (value temporary : Nat) (h : V ≤ temporary ∨ allow temporary) :
    SOutcome spillErrors (Track V allow C D U) (fun _ => Track V allow C D U)
      (rememberValue value temporary) := by
  intro s ⟨hi, hc⟩
  refine ⟨⟨hi.1, fun e he => ?_⟩, hc⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact h
  · exact hi.2 e he

theorem trim_track (maxAge : Nat) :
    SOutcome spillErrors (Track V allow C D U) (fun _ => Track V allow C D U)
      (modify fun state => { state with equations := trimEquations 3 maxAge state.equations } :
        SpillM Unit) := by
  refine SOutcome.modify' fun s ⟨hi, hc⟩ => ⟨⟨hi.1, fun e he => ?_⟩, hc⟩
  obtain ⟨o, ho, _, ht⟩ := trimEquations_mem 3 maxAge s.equations e he
  rw [ht]; exact hi.2 o ho

theorem clear_track :
    SOutcome spillErrors (Track V allow C D U) (fun _ => Track V allow C D U)
      (modify fun state => { state with equations := [] } : SpillM Unit) :=
  SOutcome.modify' fun _ ⟨hi, hc⟩ => ⟨⟨hi.1, by simp⟩, hc⟩

theorem spillTemporary_track (value : Nat) :
    SOutcome spillErrors (Track V allow C D U)
      (fun r s => Track V allow C D U s ∧ V ≤ r) (spillTemporary value) := by
  intro state ⟨hi, hc⟩
  unfold spillTemporary
  cases hv : state.variables[value]? with
  | none =>
      simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.bind, Except.pure, hv]
      show _ ∈ spillErrors; simp [spillErrors]
  | some info =>
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.bind, Except.pure, set, StateT.set, StateT.pure, hv]
    exact ⟨⟨⟨by simp; exact Nat.le_succ_of_le hi.1, hi.2⟩, hc⟩, hi.1⟩

theorem reloadValue_track (spilled : IndexSet) (value : Nat) :
    SOutcome spillErrors (Track V allow C D U)
      (fun r s => Track V allow C D (fun x => U x ∨ x = value) s ∧
        Reloaded V allow spilled value r) (reloadValue spilled value) := by
  unfold reloadValue
  refine SOutcome.ite (fun h => SOutcome.pure fun s hs =>
    ⟨hs.mono (fun _ h => h) (fun _ _ h => h) (fun _ _ h => .inl h), Or.inl ⟨by simpa using h, rfl⟩⟩)
    fun _ => ?_
  refine SOutcome.get_bind fun current _ => ?_
  split
  · rename_i equation hfind
    refine SOutcome.bind (SOutcome.modify' (Q := fun _ s => Track V allow C D U s ∧
      (V ≤ equation.temporary ∨ allow equation.temporary)) fun s hs => ?_) fun _ =>
        SOutcome.pure fun _ hs => ⟨hs.1.mono (fun _ h => h) (fun _ _ h => h) (fun _ _ h => .inl h),
          Or.inr hs.2⟩
    obtain ⟨rfl, hs⟩ := hs
    exact ⟨⟨hs.1, hs.2⟩, hs.1.2 equation (List.mem_of_find?_eq_some hfind)⟩
  · refine SOutcome.bind (SOutcome.mono (spillTemporary_track value) (fun _ hs => hs.2)
      (fun _ h => h) fun _ _ h => h) fun temporary => ?_
    refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
    refine SOutcome.mono (P := Track V allow C D U) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
      fun _ _ h => h
    refine SOutcome.bind (emit_track _) fun _ => ?_
    refine SOutcome.bind (remember_track value temporary (Or.inl ht)) fun _ =>
      SOutcome.pure fun _ hs => ⟨hs.mono (fun _ h => h) (fun x hx h => ?_) (fun x hx h => ?_),
        Or.inr (Or.inl ht)⟩
    · exact .inl h
    · simp only [LUse, instructionUses, List.mem_singleton] at h
      rcases h with h | ⟨h, _⟩
      · exact .inl h
      · exact .inr h


theorem reloadValues_track (spilled : IndexSet) :
    ∀ (values : List Nat) {U : Nat → Prop},
      SOutcome spillErrors (Track V allow C D U)
        (fun rs s => Track V allow C D (fun x => U x ∨ x ∈ values) s ∧
          Pointwise (Reloaded V allow spilled) values rs) (values.mapM (reloadValue spilled))
  | [], U => SOutcome.pure fun _ hs =>
      ⟨hs.mono (fun _ h => h) (fun _ _ h => h) (fun _ _ h => .inl h), Pointwise.nil⟩
  | value :: rest, U => by
      rw [List.mapM_cons]
      refine SOutcome.bind (reloadValue_track spilled value) fun r => ?_
      refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
      refine SOutcome.mono (P := Track V allow C D (fun x => U x ∨ x = value)) ?_
        (fun _ h => h ▸ hs) (fun _ h => h) fun _ _ h => h
      refine SOutcome.bind (reloadValues_track spilled rest) fun rs =>
        SOutcome.pure fun _ hs' => ⟨hs'.1.mono (fun _ h => h) (fun _ _ h => h) fun x _ h => ?_,
          Pointwise.cons hr hs'.2⟩
      simp only [List.mem_cons]
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- Below `V`, every reloaded value is an original one or allowed. -/
def RelP (V : Nat) (allow : Nat → Prop) (xs ys : List Nat) : Prop :=
  ∀ y ∈ ys, y < V → y ∈ xs ∨ allow y

theorem relP_of_pointwise {spilled : IndexSet} {xs ys : List Nat}
    (h : Pointwise (Reloaded V allow spilled) xs ys) : RelP V allow xs ys := by
  intro y hy hV
  obtain ⟨x, hx, hr⟩ := h.mem y hy
  rcases hr with ⟨_, rfl⟩ | hr | hr
  · exact .inl hx
  · omega
  · exact .inr hr

theorem relP_of_reloaded {spilled : IndexSet} {x y : Nat} (h : Reloaded V allow spilled x y) :
    RelP V allow [x] [y] := relP_of_pointwise (.cons h .nil)

theorem saveValue_track (spilled : IndexSet) (value : Nat) :
    SOutcome spillErrors (Track V allow C D U)
      (fun r s => Track V allow C D U s ∧
        ((r.1 = value ∧ r.2 = []) ∨ (V ≤ r.1 ∧ r.2 = [.spill r.1 value])))
      (saveValue spilled value) := by
  unfold saveValue
  refine SOutcome.bind (kill_track' value) fun _ => ?_
  refine SOutcome.ite (fun _ => SOutcome.pure fun s hs => ⟨hs, .inl ⟨rfl, rfl⟩⟩) fun _ => ?_
  refine SOutcome.bind (spillTemporary_track value) fun temporary => ?_
  refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
  refine SOutcome.mono (P := Track V allow C D U) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
    fun _ _ h => h
  exact SOutcome.bind (remember_track value temporary (Or.inl ht)) fun _ =>
    SOutcome.pure fun _ hs => ⟨hs, .inr ⟨ht, rfl⟩⟩

theorem forM_emit_track : ∀ (code : List XInstruction) {D U : Nat → Prop},
    SOutcome spillErrors (Track V allow C D U)
      (fun _ => Track V allow C (fun x => D x ∨ ∃ ins ∈ code, LKill ins x)
        (fun x => U x ∨ ∃ ins ∈ code, LUse ins x)) (code.forM emitSpill)
  | [], D, U => fun s hs => hs.mono (fun _ h => h) (fun _ _ h => h.elim id (by simp)) (fun _ _ h => .inl h)
  | ins :: rest, D, U => by
      simp only [List.forM]
      refine SOutcome.bind (emit_track ins) fun _ => ?_
      refine SOutcome.mono (forM_emit_track rest) (fun _ h => h) (fun _ h => h)
        fun _ _ h => h.mono (fun _ h => h) (fun x _ h => ?_) (fun x _ h => ?_)
      · simp only [List.mem_cons, exists_eq_or_imp] at h
        rcases h with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h
      · simp only [List.mem_cons, exists_eq_or_imp]
        rcases h with (h | ⟨h, _⟩) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)

theorem save_after_track {r value : Nat} {after : List XInstruction}
    (h : (r = value ∧ after = []) ∨ (V ≤ r ∧ after = [.spill r value])) :
    SOutcome spillErrors (Track V allow C D U)
      (fun _ => Track V allow C (fun x => D x ∨ (x = value ∧ V ≤ r)) U) (after.forM emitSpill) := by
  refine SOutcome.mono (forM_emit_track after) (fun _ h => h) (fun _ h => h)
    fun _ _ h' => h'.mono (fun _ h => h) (fun x _ hx => ?_) (fun x hV hx => ?_)
  · rcases hx with hx | ⟨rfl, hr⟩
    · exact .inl hx
    · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · omega
      · exact .inr ⟨_, List.mem_singleton_self _, rfl⟩
  · rcases hx with hx | ⟨ins, hins, hu⟩
    · exact hx
    · rcases h with ⟨_, rfl⟩ | ⟨hr, rfl⟩
      · simp at hins
      · simp only [List.mem_singleton] at hins
        subst hins
        simp only [LUse, instructionUses, List.mem_singleton] at hu
        omega


theorem reloadBuiltin_track (spilled : IndexSet) :
    ∀ (argument : builtin_arg Nat) {U : Nat → Prop},
      SOutcome spillErrors (Track V allow C D U)
        (fun a s => Track V allow C D (fun x => U x ∨ x ∈ params_of_builtin_arg argument) s ∧
          RelP V allow (params_of_builtin_arg argument) (params_of_builtin_arg a))
        (reloadBuiltin spilled argument)
  | .BA value, U => by
      unfold reloadBuiltin
      refine SOutcome.bind (reloadValue_track spilled value) fun r =>
        SOutcome.pure fun _ hs => ⟨hs.1.mono (fun _ h => h) (fun _ _ h => h) fun x _ h => ?_, ?_⟩
      · simpa [params_of_builtin_arg] using h
      · simpa [params_of_builtin_arg] using relP_of_reloaded hs.2
  | .BA_splitlong first second, U | .BA_addptr first second, U => by
      unfold reloadBuiltin
      refine SOutcome.bind (reloadBuiltin_track spilled first) fun a => ?_
      refine SOutcome.of_forall fun s ⟨hs, ha⟩ => ?_
      refine SOutcome.mono (P := Track V allow C D _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (reloadBuiltin_track spilled second) fun b =>
        SOutcome.pure fun _ hs' => ⟨hs'.1.mono (fun _ h => h) (fun _ _ h => h) fun x _ h => ?_,
          fun y hy hV => ?_⟩
      all_goals simp only [params_of_builtin_arg, List.mem_append] at *
      · rcases h with (h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rcases hy with hy | hy
        · exact (ha y hy hV).imp .inl id
        · exact (hs'.2 y hy hV).imp .inr id
  | .BA_int _, U | .BA_long _, U | .BA_float _, U | .BA_single _, U | .BA_loadstack _ _, U
  | .BA_addrstack _, U | .BA_loadglobal _ _ _, U | .BA_addrglobal _ _, U => by
      unfold reloadBuiltin
      exact SOutcome.pure fun _ hs =>
        ⟨hs.mono (fun _ h => h) (fun _ _ h => h) (fun _ _ h => .inl h), fun y hy => by
          simp [params_of_builtin_arg] at hy⟩

theorem reloadBuiltins_track (spilled : IndexSet) :
    ∀ (arguments : List (builtin_arg Nat)) {U : Nat → Prop},
      SOutcome spillErrors (Track V allow C D U)
        (fun a s => Track V allow C D (fun x => U x ∨ x ∈ params_of_builtin_args arguments) s ∧
          RelP V allow (params_of_builtin_args arguments) (params_of_builtin_args a))
        (arguments.mapM (reloadBuiltin spilled))
  | [], U => SOutcome.pure fun _ hs =>
      ⟨hs.mono (fun _ h => h) (fun _ _ h => h) (fun _ _ h => .inl h), fun y hy => by
        simp [params_of_builtin_args] at hy⟩
  | argument :: rest, U => by
      rw [List.mapM_cons]
      refine SOutcome.bind (reloadBuiltin_track spilled argument) fun a => ?_
      refine SOutcome.of_forall fun s ⟨hs, ha⟩ => ?_
      refine SOutcome.mono (P := Track V allow C D _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (reloadBuiltins_track spilled rest) fun b =>
        SOutcome.pure fun _ hs' => ⟨hs'.1.mono (fun _ h => h) (fun _ _ h => h) fun x _ h => ?_,
          fun y hy hV => ?_⟩
      all_goals simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at *
      · rcases h with (h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rcases hy with hy | hy
        · exact (ha y hy hV).imp .inl id
        · exact (hs'.2 y hy hV).imp .inr id

/-- What saving a builtin result produces. -/
def Saved (V : Nat) (res res' : builtin_res Nat) (after : List XInstruction) : Prop :=
  (∀ y ∈ params_of_builtin_res res', y < V → y ∈ params_of_builtin_res res) ∧
    (∀ ins ∈ after, ∃ t v, ins = .spill t v ∧ V ≤ t) ∧
    ∀ y ∈ params_of_builtin_res res, y < V → y ∈ params_of_builtin_res res' ∨ Saved.spill' y after
where
  spill' (y : Nat) (after : List XInstruction) : Prop := ∃ t, XInstruction.spill t y ∈ after

theorem saveBuiltin_track (spilled : IndexSet) :
    ∀ (result : builtin_res Nat),
      SOutcome spillErrors (Track V allow C D U)
        (fun r s => Track V allow C D U s ∧ Saved V result r.1 r.2) (saveBuiltin spilled result)
  | .BR value => by
      unfold saveBuiltin
      refine SOutcome.bind (saveValue_track spilled value) fun r =>
        SOutcome.pure fun _ hs => ⟨hs.1, ?_⟩
      rcases hs.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨fun y hy _ => ?_, fun ins hi => by simp [h2] at hi, fun y hy _ => ?_⟩
        · simpa [params_of_builtin_res, h1] using hy
        · simp only [params_of_builtin_res, List.mem_singleton] at hy ⊢; exact .inl (hy.trans h1.symm)
      · refine ⟨fun y hy hV => ?_, fun ins hi => ?_, fun y hy _ => ?_⟩
        · simp only [params_of_builtin_res, List.mem_singleton] at hy; omega
        · simp only [h2, List.mem_singleton] at hi; exact ⟨_, _, hi, h1⟩
        · simp only [params_of_builtin_res, List.mem_singleton] at hy
          subst hy
          exact .inr ⟨r.1, by simp [h2]⟩
  | .BR_none => by
      unfold saveBuiltin
      exact SOutcome.pure fun _ hs => ⟨hs, fun y hy => by simp [params_of_builtin_res] at hy,
        fun _ hi => by simp at hi, fun y hy => by simp [params_of_builtin_res] at hy⟩
  | .BR_splitlong high low => by
      unfold saveBuiltin
      refine SOutcome.bind (saveBuiltin_track spilled high) fun h' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hh⟩ => ?_
      refine SOutcome.mono (P := Track V allow C D U) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (saveBuiltin_track spilled low) fun l' =>
        SOutcome.pure fun _ hs' => ⟨hs'.1, ?_, ?_, ?_⟩
      · intro y hy hV
        simp only [params_of_builtin_res, List.mem_append] at hy ⊢
        rcases hy with hy | hy
        · exact .inl (hh.1 y hy hV)
        · exact .inr (hs'.2.1 y hy hV)
      · intro ins hi
        rcases List.mem_append.1 hi with hi | hi
        · exact hh.2.1 ins hi
        · exact hs'.2.2.1 ins hi
      · intro y hy hV
        simp only [params_of_builtin_res, List.mem_append, Saved.spill'] at hy ⊢
        rcases hy with hy | hy
        · rcases hh.2.2 y hy hV with h | ⟨t, ht⟩
          · exact .inl (.inl h)
          · exact .inr ⟨t, .inl ht⟩
        · rcases hs'.2.2.2 y hy hV with h | ⟨t, ht⟩
          · exact .inl (.inr h)
          · exact .inr ⟨t, .inr ht⟩


theorem saved_kill {res res' : builtin_res Nat} {after : List XInstruction} {e : external_function}
    {a a' : List (builtin_arg Nat)} {D : Nat → Prop} (hsv : Saved V res res' after) (x : Nat) (hV : x < V)
    (hx : LKill (.builtin e a res) x) :
    (D x ∨ LKill (.builtin e a' res') x) ∨ ∃ ins ∈ after, LKill ins x := by
  simp only [LKill] at hx ⊢
  rcases hsv.2.2 x hx hV with h | ⟨t, ht⟩
  · exact .inl (.inr h)
  · exact .inr ⟨_, ht, rfl⟩

theorem saved_use {res res' : builtin_res Nat} {after : List XInstruction} {e : external_function}
    {a a' : List (builtin_arg Nat)} {D U : Nat → Prop} (hsv : Saved V res res' after) (x : Nat)
    (hV : x < V)
    (hx : (U x ∨ (LUse (.builtin e a' res') x ∧ ¬ D x)) ∨ ∃ ins ∈ after, LUse ins x)
    (hU : U x ∨ LUse (.builtin e a' res') x → LUse (.builtin e a res) x) :
    LUse (.builtin e a res) x := by
  rcases hx with (hx | ⟨hx, _⟩) | ⟨ins, hins, hu⟩
  · exact hU (.inl hx)
  · exact hU (.inr hx)
  · obtain ⟨t, v, rfl, ht⟩ := hsv.2.1 ins hins
    simp only [LUse, instructionUses, List.mem_singleton] at hu
    omega

macro "fin_gk" : tactic =>
  `(tactic| first
    | (simp only [LKill, LUse, instructionUses, targetUses, List.mem_singleton,
        List.mem_cons, List.mem_append, false_or, or_false, not_false_eq_true, and_true, true_and,
        RelP] at * <;> grind)
    | grind)

theorem reloaded_fresh {spilled : IndexSet} {value result : Nat}
    (h : Reloaded V NoAllow spilled value result) (hs : spilled.contains value = true) :
    V ≤ result := reloaded_spilled h hs

/-- One spilled instruction reads at most what the original reads and kills at least what it
kills, below `V`. -/
theorem spillInstruction_track (spilled : IndexSet) (maxAge : Nat) (ins : XInstruction) :
    SOutcome spillErrors (Track V NoAllow C (fun _ => False) (fun _ => False))
      (fun _ => Track V NoAllow C (LKill ins) (LUse ins)) (spillInstruction spilled maxAge ins) := by
  unfold spillInstruction
  refine SOutcome.bind (trim_track maxAge) fun _ => ?_
  cases ins with
  | move source destination =>
      refine SOutcome.ite (fun _ => ?_) fun _ => ?_
      · refine SOutcome.bind clear_track fun _ => ?_
        refine SOutcome.bind (emit_track _) fun _ => ?_
        refine SOutcome.mono clear_track (fun _ h => h) (fun _ h => h) fun _ _ h => ?_
        refine h.mono (fun _ h => h) (fun x _ hx => .inr hx) (fun x hV hx => ?_)
        rcases hx with hx | ⟨hx, _⟩
        · exact hx.elim
        · exact hx
      refine SOutcome.ite (fun hboth => ?_) fun _ => ?_
      · simp only [Bool.and_eq_true] at hboth
        refine SOutcome.bind (reloadValue_track spilled source) fun temporary => ?_
        refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
        refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
          fun _ _ h => h
        refine SOutcome.bind (emit_track _) fun _ => ?_
        refine SOutcome.bind (kill_track' destination) fun _ => ?_
        refine SOutcome.mono (remember_track destination temporary
          (Or.inl (reloaded_fresh ht hboth.1))) (fun _ h => h) (fun _ h => h) fun _ _ h => ?_
        refine h.mono (fun _ h => h) (fun x _ hx => ?_) (fun x hV hx => ?_)
        · simp only [LKill] at hx ⊢; exact .inr hx
        · have := reloaded_fresh ht hboth.1
          simp only [LUse, LKill, instructionUses, List.mem_singleton] at hx ⊢
          grind
      · refine SOutcome.bind (emit_track _) fun _ => ?_
        refine SOutcome.mono (kill_track' destination) (fun _ h => h) (fun _ h => h) fun _ _ h => ?_
        refine h.mono (fun _ h => h) (fun x _ hx => .inr hx) (fun x hV hx => ?_)
        rcases hx with hx | ⟨hx, _⟩
        · exact hx.elim
        · exact hx
  | reload | spill => exact SOutcome.throw (by simp [spillErrors])
  | parmove sources destinations integerTemp floatTemp =>
      refine SOutcome.bind (emit_track _) fun _ => ?_
      refine SOutcome.mono (SOutcome.forM _ _ fun value _ => kill_track' value) (fun _ h => h)
        (fun _ h => h) fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
      · fin_gk
      · fin_gk
  | op operation arguments result =>
      dsimp only
      split
      · rename_i first rest htwo
        split
        · refine SOutcome.bind (reloadValues_track spilled rest) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
          have hr' := relP_of_pointwise hr
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.mono (kill_track' result) (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          · fin_gk
          · fin_gk
        · refine SOutcome.bind (spillTemporary_track result) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (reloadValues_track spilled rest) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
          have hr' := relP_of_pointwise hr
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (kill_track' result) fun _ => ?_
          refine SOutcome.mono (remember_track result temporary (Or.inl ht)) (fun _ h => h)
            (fun _ h => h) fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          · fin_gk
          · fin_gk
        · refine SOutcome.bind (SOutcome.mono (kill_track result) (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (allow' := fun t => t = result) (fun _ h => h.1.elim)
              (fun _ _ h => h) (fun _ _ h => h)) fun _ => ?_
          refine SOutcome.bind (remember_track first result (Or.inr rfl)) fun _ => ?_
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (reloadValues_track spilled rest) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
          have hr' := relP_of_pointwise hr
          refine SOutcome.mono (P := Track V (fun t => t = result) C _ _) ?_ (fun _ h => h ▸ hs)
            (fun _ h => h) fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.mono (kill_track result) (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (fun _ h => h.2 h.1) (fun x hV hx => ?_) (fun x hV hx => ?_)
          · fin_gk
          · fin_gk
        · refine SOutcome.bind (spillTemporary_track result) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (remember_track first temporary (Or.inl ht)) fun _ => ?_
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (reloadValues_track spilled rest) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
          have hr' := relP_of_pointwise hr
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (kill_track' result) fun _ => ?_
          refine SOutcome.bind (kill_track' temporary) fun _ => ?_
          refine SOutcome.mono (remember_track result temporary (Or.inl ht)) (fun _ h => h)
            (fun _ h => h) fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          · fin_gk
          · fin_gk
      · refine SOutcome.bind (reloadValues_track spilled _) fun arguments' => ?_
        refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
        have hr' := relP_of_pointwise hr
        refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
          fun _ _ h => h
        refine SOutcome.bind (saveValue_track spilled result) fun r => ?_
        obtain ⟨r, after⟩ := r
        refine SOutcome.of_forall fun s ⟨hs, hsv⟩ => ?_
        refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
          fun _ _ h => h
        refine SOutcome.bind (emit_track _) fun _ => ?_
        refine SOutcome.mono (save_after_track hsv) (fun _ h => h) (fun _ h => h)
          fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
        · simp only at hsv; fin_gk
        · simp only at hsv; fin_gk
  | load chunk address arguments destination =>
      refine SOutcome.bind (reloadValues_track spilled arguments) fun arguments' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
      have hr' := relP_of_pointwise hr
      refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (saveValue_track spilled destination) fun r => ?_
      obtain ⟨r, after⟩ := r
      refine SOutcome.of_forall fun s ⟨hs, hsv⟩ => ?_
      refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (emit_track _) fun _ => ?_
      refine SOutcome.mono (save_after_track hsv) (fun _ h => h) (fun _ h => h)
        fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
      · simp only at hsv; fin_gk
      · simp only at hsv; fin_gk
  | store chunk address arguments source =>
      refine SOutcome.bind (reloadValues_track spilled arguments) fun arguments' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
      have hr' := relP_of_pointwise hr
      refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (reloadValue_track spilled source) fun source' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hr2⟩ => ?_
      have hr2' := relP_of_reloaded hr2
      refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.mono (emit_track _) (fun _ h => h) (fun _ h => h)
        fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
      all_goals fin_gk
  | call sign target arguments results =>
      refine SOutcome.bind clear_track fun _ => ?_
      cases target with
      | inl value =>
          refine SOutcome.bind (SOutcome.map (reloadValue_track spilled value)
            (Q := fun t s => Track V NoAllow C _ _ s ∧ ∃ a, t = Sum.inl a ∧ Reloaded V NoAllow spilled value a)
            fun a s h => ⟨h.1, a, rfl, h.2⟩) fun t => ?_
          refine SOutcome.of_forall fun s ⟨hs, a, hta, hr⟩ => ?_
          subst hta
          have hr' := relP_of_reloaded hr
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.mono clear_track (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          all_goals fin_gk
      | inr symbol =>
          refine SOutcome.bind (SOutcome.pure (Q := fun t s => Track V NoAllow C _ _ s ∧ t = Sum.inr symbol)
            fun s h => ⟨h, rfl⟩) fun t => ?_
          refine SOutcome.of_forall fun s ⟨hs, hta⟩ => ?_
          subst hta
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.mono clear_track (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          all_goals fin_gk
  | tailcall sign target arguments =>
      refine SOutcome.bind clear_track fun _ => ?_
      cases target with
      | inl value =>
          refine SOutcome.bind (SOutcome.map (reloadValue_track spilled value)
            (Q := fun t s => Track V NoAllow C _ _ s ∧ ∃ a, t = Sum.inl a ∧ Reloaded V NoAllow spilled value a)
            fun a s h => ⟨h.1, a, rfl, h.2⟩) fun t => ?_
          refine SOutcome.of_forall fun s ⟨hs, a, hta, hr⟩ => ?_
          subst hta
          have hr' := relP_of_reloaded hr
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.mono clear_track (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          all_goals fin_gk
      | inr symbol =>
          refine SOutcome.bind (SOutcome.pure (Q := fun t s => Track V NoAllow C _ _ s ∧ t = Sum.inr symbol)
            fun s h => ⟨h, rfl⟩) fun t => ?_
          refine SOutcome.of_forall fun s ⟨hs, hta⟩ => ?_
          subst hta
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.mono clear_track (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          all_goals fin_gk
  | cond condition arguments ifTrue ifFalse =>
      refine SOutcome.bind (reloadValues_track spilled arguments) fun arguments' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
      have hr' := relP_of_pointwise hr
      refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.mono (emit_track _) (fun _ h => h) (fun _ h => h)
        fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
      all_goals fin_gk
  | jumptable argument targets =>
      refine SOutcome.bind (reloadValue_track spilled argument) fun argument' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
      have hr' := relP_of_reloaded hr
      refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.mono (emit_track _) (fun _ h => h) (fun _ h => h)
        fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
      all_goals fin_gk
  | ret arguments =>
      refine SOutcome.bind (emit_track _) fun _ => ?_
      refine SOutcome.mono clear_track (fun _ h => h) (fun _ h => h)
        fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
      all_goals fin_gk
  | branch node =>
      refine SOutcome.mono (emit_track _) (fun _ h => h) (fun _ h => h)
        fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
      all_goals fin_gk
  | builtin external arguments result =>
      obtain ⟨e, he⟩ : ∃ e, e = external := ⟨_, rfl⟩
      cases external
      all_goals dsimp only
      case EF_annot | EF_debug =>
          try refine SOutcome.bind (SOutcome.forM _ _ fun v _ => kill_track' v) fun _ => ?_
          refine SOutcome.bind (saveBuiltin_track spilled result) fun r => ?_
          obtain ⟨r, after⟩ := r
          refine SOutcome.of_forall fun s ⟨hs, hsv⟩ => ?_
          dsimp only at hsv ⊢
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.mono (forM_emit_track after) (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.mono (fun _ h => h) (fun x hV hx => ?_) (fun x hV hx => ?_)
          · exact saved_kill (D := fun _ => False) (a' := arguments) hsv x hV hx
          · exact saved_use (U := fun _ => False) (D := fun _ => False) (a' := arguments) hsv x hV hx
              (fun h => h.elim False.elim fun h' => by
                first
                  | exact h'
                  | (simp only [LUse, instructionUses] at h' ⊢)
                  | (simp only [LUse, instructionUses] at h' ⊢; exact h'))
      all_goals
          -- Inline assembly first forgets the reload equations.
          try refine SOutcome.bind clear_track fun _ => ?_
          refine SOutcome.bind (reloadBuiltins_track spilled arguments) fun arguments' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hr⟩ => ?_
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (saveBuiltin_track spilled result) fun r => ?_
          obtain ⟨r, after⟩ := r
          refine SOutcome.of_forall fun s ⟨hs, hsv⟩ => ?_
          dsimp only at hsv ⊢
          refine SOutcome.mono (P := Track V NoAllow C _ _) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emit_track _) fun _ => ?_
          refine SOutcome.bind (forM_emit_track after) fun _ => ?_
          refine SOutcome.of_forall fun s hs => ?_
          have hfinal : Track V NoAllow C (LKill (.builtin e arguments result))
              (LUse (.builtin e arguments result)) s := by
            subst he
            refine hs.mono (fun _ h => h) (fun x hV hx => saved_kill (D := fun _ => False) (a' := arguments') hsv x hV hx) (fun x hV hx => ?_)
            refine saved_use (U := fun x => False ∨ x ∈ params_of_builtin_args arguments) (D := fun _ => False) (a' := arguments') hsv x hV hx fun h => ?_
            simp only [LUse, instructionUses] at h ⊢
            rcases h with (h | h) | h
            · exact h.elim
            · exact h
            · exact (hr x h hV).elim id False.elim
          subst he
          first
            | exact SOutcome.pure fun _ h => h ▸ hfinal
            | exact SOutcome.mono clear_track (fun _ h => h ▸ hfinal) (fun _ h => h) fun _ _ h => h


/-! ## A whole block -/

/-- `N` is `L` with each instruction replaced by code that reads and kills like it. -/
inductive Segs (V : Nat) : List XInstruction → List XInstruction → Prop
  | nil : Segs V [] []
  | cons {i : XInstruction} {seg rest N : List XInstruction} :
      GK V (LKill i) (LUse i) seg → Segs V rest N → Segs V (i :: rest) (seg ++ N)

theorem Segs.refl (V : Nat) : ∀ L : List XInstruction, Segs V L L
  | [] => .nil
  | i :: L => by
      have := Segs.cons (GK.single V i) (Segs.refl V L)
      simpa using this

theorem Segs.append_left {V : Nat} : ∀ {L1 L2 N : List XInstruction}, Segs V (L1 ++ L2) N →
    ∃ N1 N2, N = N1 ++ N2 ∧ Segs V L1 N1 ∧ Segs V L2 N2
  | [], _, N, h => ⟨[], N, rfl, .nil, h⟩
  | i :: L1, L2, _, .cons (seg := seg) (N := N) hg h => by
      obtain ⟨N1, N2, rfl, h1, h2⟩ := Segs.append_left h
      exact ⟨seg ++ N1, N2, by simp, .cons hg h1, h2⟩

/-- `spillInstruction_track` for a step of a block. -/
theorem spillStep_track (spilled : IndexSet) (maxAge : Nat) (b : Bool) (ins : XInstruction) :
    SOutcome spillErrors (Track V NoAllow C (fun _ => False) (fun _ => False))
      (fun _ => Track V NoAllow C (LKill ins) (LUse ins)) (spillStep spilled maxAge b ins) := by
  unfold spillStep
  split
  · exact SOutcome.bind clear_track fun _ =>
      SOutcome.bind (spillInstruction_track spilled maxAge ins) fun _ => clear_track
  · exact spillInstruction_track spilled maxAge ins

theorem forM_spill_track (spilled : IndexSet) (maxAge : Nat) (b : Bool) :
    ∀ (L C : List XInstruction),
      SOutcome spillErrors (fun s => Inv V NoAllow s ∧ s.code.toList = C)
        (fun _ s => Inv V NoAllow s ∧ ∃ N, s.code.toList = C ++ N ∧ Segs V L N)
        (L.forM (spillStep spilled maxAge b))
  | [], C => fun s hs => ⟨hs.1, [], by simp [hs.2], .nil⟩
  | i :: L, C => by
      simp only [List.forM]
      refine SOutcome.bind (SOutcome.mono (spillStep_track (V := V) (C := C) spilled maxAge b i)
        (fun s hs => ⟨hs.1, [], by simp [hs.2], GK.nil V⟩) (fun _ h => h) fun _ _ h => h) fun _ => ?_
      refine SOutcome.of_forall fun s ⟨hi, seg, hs, hg⟩ => ?_
      refine SOutcome.mono (forM_spill_track spilled maxAge b L (C ++ seg)) (fun _ h => h ▸ ⟨hi, hs⟩)
        (fun _ h => h) fun _ _ ⟨hi', N, hN, hseg⟩ => ⟨hi', seg ++ N, by simp [hN], .cons hg hseg⟩

/-! ## Dead-code elimination -/

/-- When an instruction counts as live in `liveBefore`. -/
def LiveCond (f : XFunction) (A : IndexSet) : XInstruction → Prop
  | .move s d | .reload s d => (A.contains d || fixedStack f s) = true
  -- A spill always reads its source (`liveBefore`).
  | .spill _ _ => True
  | .op _ _ d | .load _ _ _ d => A.contains d = true
  | _ => True

theorem liveCond_of_elim (f : XFunction) (i : XInstruction) (A : IndexSet) (ins : XInstruction)
    (hns : isSpillCode i = false) (h : ins ∈ eliminateInstruction f i A) : LiveCond f A ins := by
  cases i with
  | reload | spill => simp [isSpillCode] at hns
  | move s d =>
      simp only [eliminateInstruction] at h
      split at h
      · simp only [List.mem_singleton] at h; subst h; assumption
      · simp at h
  | op o args d | load c ad args d =>
      simp only [eliminateInstruction] at h
      split at h
      · simp only [List.mem_singleton] at h; subst h; assumption
      · simp at h
  | parmove srcs dsts t1 t2 =>
      simp only [eliminateInstruction] at h
      split at h
      · simp at h
      · rename_i s d hP
        simp only [List.mem_singleton] at h; subst h
        have : (s, d) ∈ (srcs.zip dsts).filter fun p => A.contains p.2 || fixedStack f p.1 := by
          rw [hP]; simp
        exact (List.mem_filter.1 this).2
      · simp only [List.mem_singleton] at h; subst h; trivial
  | builtin ef args res =>
      cases ef <;> simp only [eliminateInstruction, List.mem_singleton] at h <;> subst h <;> trivial
  | _ => simp only [eliminateInstruction, List.mem_singleton] at h; subst h; trivial

theorem live_exact (f : XFunction) (A : IndexSet) (ins : XInstruction) (hc : LiveCond f A ins)
    (x : Nat) (h : (x ∈ A ∧ ¬ LKill ins x) ∨ LUse ins x) : x ∈ liveBefore f ins A := by
  cases ins with
  | spill s d =>
      simp only [liveBefore, Bool.or_true, ↓reduceIte]
      simp only [mem_insert', mem_erase', LKill, LUse, instructionUses, List.mem_singleton] at h ⊢
      grind
  | move s d | reload s d =>
      simp only [liveBefore, LiveCond] at hc ⊢
      simp only [hc, ↓reduceIte]
      simp only [mem_insert', mem_erase', LKill, LUse, instructionUses, List.mem_singleton] at h ⊢
      grind
  | op _ args d | load _ _ args d =>
      simp only [liveBefore, LiveCond] at hc ⊢
      simp only [hc, ↓reduceIte]
      simp only [mem_addUses, mem_erase', LKill, LUse, instructionUses] at h ⊢
      grind
  | builtin e args res =>
      cases e <;>
        simp only [liveBefore, mem_addUses, mem_setRemove, LKill, LUse, instructionUses] at h ⊢ <;>
        grind
  | _ =>
      simp only [liveBefore, mem_addUses, mem_setRemove, mem_insert', mem_setOfList, LKill, LUse,
        instructionUses, List.mem_cons, List.mem_singleton] at h ⊢ <;>
      grind

theorem elim_cases (f : XFunction) (i : XInstruction) (A : IndexSet) :
    eliminateInstruction f i A = [] ∨ ∃ ins, eliminateInstruction f i A = [ins] := by
  cases i
  case builtin ef args res => cases ef <;> simp [eliminateInstruction]
  all_goals (simp only [eliminateInstruction]; try split) <;> simp

/-- **Block simulation.** Code that rewrites the dead-code-eliminated block instruction by
instruction keeps original variables live only where the original block had them live. -/
theorem block_lo (f0 g : XFunction) (V : Nat) :
    ∀ (b0 : List XInstruction) (A : IndexSet) (N : List XInstruction) (X : IndexSet),
      (∀ i ∈ b0, ParmoveWF i ∧ isSpillCode i = false) → Segs V (eliminateBlock f0 b0 A) N →
      (∀ x ∈ X, x < V → x ∈ A) →
      ∀ x ∈ N.foldr (liveBefore g) X, x < V → x ∈ b0.foldr (liveBefore f0) A
  | [], A, N, X, _, hs, hS => by
      cases hs; exact hS
  | i :: rest, A, N, X, hwf, hs, hS => by
      have hcode : eliminateBlock f0 (i :: rest) A =
          eliminateInstruction f0 i (rest.foldr (liveBefore f0) A) ++ eliminateBlock f0 rest A := by
        simp only [eliminateBlock, List.foldr_cons, eliminateBlock_fst]
      rw [hcode] at hs
      obtain ⟨N1, N2, rfl, h1, h2⟩ := Segs.append_left hs
      have ih := block_lo f0 g V rest A N2 X (fun j hj => hwf j (by simp [hj])) h2 hS
      intro x hx hV
      rw [List.foldr_append] at hx
      have hsub := eliminate_sub f0 i (rest.foldr (liveBefore f0) A) (hwf i (by simp)).1
      rcases elim_cases f0 i (rest.foldr (liveBefore f0) A) with he | ⟨ins, he⟩
      · rw [he] at h1 hsub
        cases h1
        exact hsub x (ih x hx hV)
      · rw [he] at h1 hsub
        cases h1 with
        | cons hg hn =>
          cases hn
          rw [List.append_nil] at hx
          have hc := liveCond_of_elim f0 i _ ins (hwf i (by simp)).2 (by rw [he]; simp)
          refine hsub x ?_
          simp only [List.foldr_cons, List.foldr_nil]
          rcases hg g _ x hx hV with ⟨hx, hk⟩ | hu
          · exact live_exact f0 _ ins hc x (.inl ⟨ih x hx hV, hk⟩)
          · exact live_exact f0 _ ins hc x (.inr hu)


/-! ## The block traversal -/

/-- Every block so far rewrites its original instruction by instruction. -/
def BlocksSeg (original : XFunction) (blocks : Array XBlock) : Prop :=
  ∀ (j : Nat) (b : XBlock), blocks[j]? = some b →
    ∃ b0, original.blocks[j]? = some b0 ∧ Segs original.variables.size b0.instructions b.instructions

theorem spillTraversal_segs (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (hsize : original.variables.size ≤ state.variables.size)
    (hblocks : BlocksSeg original blocks)
    (hpending : ∀ entry ∈ pending, ∀ e ∈ entry.2, original.variables.size ≤ e.temporary) :
    Outcome spillErrors (fun result => BlocksSeg original result.1)
      (spillTraversal original spilled maxAge pending visited blocks state) := by
  match hp : pending with
  | [] =>
      rw [spillTraversal]
      exact hblocks
  | (index, equations) :: pending =>
      rw [spillTraversal]
      by_cases hvisited : visited.contains index
      · simp only [hvisited, ↓reduceDIte]
        exact spillTraversal_segs original spilled maxAge pending visited blocks state hsize hblocks
          fun entry hentry => hpending entry (by simp [hentry])
      · simp only [hvisited, Bool.false_eq_true, ↓reduceDIte]
        have hentry := hpending (index, equations) (by simp)
        split
        · exact Outcome.throw (by simp [spillErrors])
        rename_i block hblock
        let start : SpillState := { state with equations, code := #[] }
        have hstart : Inv original.variables.size NoAllow start ∧ start.code.toList = [] :=
          ⟨⟨hsize, fun e he => Or.inl (hentry e he)⟩, by simp [start]⟩
        refine Outcome.bind (forM_spill_track spilled maxAge (touchesOutside block) block.instructions [] start hstart)
          fun result hresult => ?_
        obtain ⟨_, final⟩ := result
        obtain ⟨hinv, N, hN, hseg⟩ := hresult
        refine spillTraversal_segs original spilled maxAge _ _ _ final hinv.1 (fun j b hb => ?_)
          (fun entry hentry' => ?_)
        · simp only [Array.set!, getElem?_setIfInBounds_eq] at hb
          split at hb
          · rename_i hj
            subst hj
            split at hb
            · cases hb
              refine ⟨block, hblock, ?_⟩
              have : final.code.toList = N := by simpa using hN
              simpa [this] using hseg
            · cases hb
          · exact hblocks j b hb
        · rcases List.mem_append.mp hentry' with hentry' | hentry'
          · obtain ⟨successor, _, hsuccessor⟩ := List.mem_filterMap.mp hentry'
            split at hsuccessor
            · split at hsuccessor
              · cases hsuccessor
                exact fun e he => (hinv.2 e he).elim id False.elim
              · cases hsuccessor
            · cases hsuccessor
          · exact hpending entry (by simp [hentry'])
termination_by (Measures.unvisited visited original.blocks.size, pending.length)
decreasing_by
  all_goals subst hp
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    apply Measures.unvisited_insert_lt
    · exact (Array.getElem?_eq_some_iff.mp ‹original.blocks[index]? = some _›).1
    · exact Bool.eq_false_iff.mpr ‹_›

theorem insertSpills_segs {original g : XFunction} {spilled : IndexSet} {round n : Nat}
    (h : insertSpills original spilled round = .ok (g, n)) : BlocksSeg original g.blocks := by
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  generalize hpend : List.map (fun index => ((index, []) : Nat × List Equation)) _ = pend at h1
  generalize hage : (if round ≤ 10 then 3 else if round ≤ 20 then 1 else 0) = age at h1
  have hT := spillTraversal_segs original spilled age pend {} original.blocks
    { variables := original.variables } (Nat.le_refl _)
    (fun j b hb => ⟨b, hb, Segs.refl _ _⟩) (by
      intro q hq e he
      rw [← hpend] at hq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      simp at he)
  rw [h1] at hT
  exact hT


/-! ## The final round's liveness -/

open BudgetAnnotation XTLFixed in
/-- The trace's first round: the inferred types, the built XTL and its liveness. -/
theorem trace_initial {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∃ types, Backend.RTLtyping.type_function cfg source = .OK types ∧
      buildXTL cfg source types = .ok t.initial ∧ analyzeLiveness t.initial = .ok t.initialLiveness ∧
      ∃ instrs, splitLiveRanges source types = .ok (t.ranges, t.parameters, instrs) := by
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · rename_i types htypes
    obtain ⟨_, hty, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hty
    subst hty
    obtain ⟨⟨R, P, I⟩, hsplit, h⟩ := ex_bind_eq_ok h
    obtain ⟨initial, hinit, h⟩ := ex_bind_eq_ok h
    obtain ⟨L0, hL0, h⟩ := ex_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨types, htypes, hinit, hL0, I, hsplit⟩
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem parmoveWF_of_wf {n : Nat} {i : XInstruction} (h : InstrWF n i) : ParmoveWF i := by
  cases i <;> first | trivial | exact h.2

/-- The first liveness plus the fresh variables `[V, N)`, on every block. -/
def padded (L : Liveness) (n V N : Nat) : Liveness :=
  { before := Array.ofFn (n := n) fun i => setUnion (L.before[i.1]?.getD {}) (setOfList (List.range' V (N - V)))
    after := Array.ofFn (n := n) fun i => setUnion (L.after[i.1]?.getD {}) (setOfList (List.range' V (N - V))) }

theorem padded_before {L : Liveness} {n V N i x : Nat} :
    x ∈ (padded L n V N).before[i]?.getD {} ↔ i < n ∧ (x ∈ L.before[i]?.getD {} ∨ (V ≤ x ∧ x < N)) := by
  simp only [padded, Array.getElem?_ofFn]
  by_cases hi : i < n
  · simp [hi, mem_setUnion, mem_setOfList, List.mem_range']
    constructor
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨x - V, by omega, by omega⟩
  · simp only [hi, ↓reduceDIte]; simp [hi]

theorem padded_after {L : Liveness} {n V N i x : Nat} :
    x ∈ (padded L n V N).after[i]?.getD {} ↔ i < n ∧ (x ∈ L.after[i]?.getD {} ∨ (V ≤ x ∧ x < N)) := by
  simp only [padded, Array.getElem?_ofFn]
  by_cases hi : i < n
  · simp [hi, mem_setUnion, mem_setOfList, List.mem_range']
    constructor
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨x - V, by omega, by omega⟩
  · simp only [hi, ↓reduceDIte]; simp [hi]

open BudgetAnnotation XTLFixed TraceConflicts in
/-- **Original variables live in the final round were live in the first round.** -/
theorem trace_live_original {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (i x : Nat) (hx : x < t.initial.variables.size) :
    (x ∈ t.liveness.before[i]?.getD {} → x ∈ t.initialLiveness.before[i]?.getD {}) ∧
      (x ∈ t.liveness.after[i]?.getD {} → x ∈ t.initialLiveness.after[i]?.getD {}) := by
  obtain ⟨types, htypes, hinit, hL0, -⟩ := trace_initial h
  have hwt := Backend.RTLtyping.type_function_correct cfg source _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit
  obtain ⟨-, -, hvars1, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  obtain ⟨hpost0, -, hcfg⟩ := trace_liveness cfg context source t h hpred0
  have hfin := trace_final h
  have hwfg := trace_wf h
  have hseg : BlocksSeg (eliminateDeadCode t.initial t.initialLiveness).1 t.function.blocks ∧
      t.initial.variables.size ≤ t.function.variables.size := by
    rcases hfin.1 with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact ⟨fun j b hb => ⟨b, hb, Segs.refl _ _⟩, by rw [hvars1]; exact Nat.le_refl _⟩
    · refine ⟨insertSpills_segs hs, ?_⟩
      have := (insertSpills_ext hs).1
      rw [hvars1] at this; exact this
  obtain ⟨hseg, hVN⟩ := hseg
  have hbnd0 : ∀ j y, y ∈ t.initialLiveness.after[j]?.getD {} → y < t.initial.variables.size :=
    fun j y hy =>
    universe_lt hwf0 ((analyzeLiveness_bound hL0).2 j y hy)
  let P := padded t.initialLiveness t.function.blocks.size t.initial.variables.size
    t.function.variables.size
  have hP : PostFixpoint t.function P := by
    intro j b hb
    obtain ⟨b0', hb0', hsegb⟩ := hseg j b hb
    rw [eliminateDeadCode_blocks] at hb0'
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb0'
    have hj : j < t.function.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
    have hsucc : b.successors = b0.successors := by
      have := hcfg j
      rw [hb, hb0] at this
      simp only [Option.map_some, Option.some.injEq, blockShape, Prod.mk.injEq] at this
      exact this.2.1
    obtain ⟨hedge0, hbody0⟩ := hpost0 j b0 hb0
    refine ⟨fun s hs y hy => ?_, fun y hy => ?_⟩
    · rw [padded_before] at hy
      rw [padded_after]
      refine ⟨hj, hy.2.imp (fun hy => hedge0 s (hsucc ▸ hs) y hy) id⟩
    · rw [padded_before]
      refine ⟨hj, ?_⟩
      by_cases hyV : y < t.initial.variables.size
      · have hmem : b0 ∈ t.initial.blocks.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb0
        have hins : ∀ k ∈ b0.instructions, ParmoveWF k ∧ isSpillCode k = false := fun k hk =>
          ⟨parmoveWF_of_wf ((hwf0.2 b0 hmem).2 k hk), hno0 b0 hmem k hk⟩
        refine .inl (hbody0 y (block_lo t.initial t.function _ b0.instructions _ b.instructions _
          hins (by rw [hvars1] at hsegb; exact hsegb) (fun z hz hzV => ?_) y hy hyV))
        rw [padded_after] at hz
        exact hz.2.elim id fun h => absurd hzV (by omega)
      · have hbm : b ∈ t.function.blocks.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb
        have hb := foldr_bnd t.function b.instructions (fun k hk => (hwfg.2 b hbm).2 k hk)
          (S := P.after[j]?.getD {}) (fun z hz => by
            rw [padded_after] at hz
            rcases hz.2 with hz | hz
            · exact Nat.lt_of_lt_of_le (hbnd0 j z hz) hVN
            · exact hz.2)
        exact .inr ⟨by omega, hb y hy⟩
  have hbelow := SlotSeparation.analyzeLiveness_least hfin.2.1 hP i
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have := (padded_before).1 (hbelow.1 x hy)
    exact this.2.elim id fun h => absurd hx (by omega)
  · have := (padded_after).1 (hbelow.2 x hy)
    exact this.2.elim id fun h => absurd hx (by omega)

end CompCert4Lean.Allocator.Complete.SpillLiveness
