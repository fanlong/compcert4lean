import CompCert4Lean.Allocator.SpillShape
import CompCert4Lean.Allocator.LivenessRounds
import CompCert4Lean.Allocator.SlotSeparation
import CompCert4Lean.Allocator.TraceConflicts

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

namespace CompCert4Lean.Allocator.SpillLiveness

open Common.AST Backend.Locations
open CompCert4Lean.Allocator LivenessSound SpillShape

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

end CompCert4Lean.Allocator.SpillLiveness
