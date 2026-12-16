import CompCert4Lean.Allocator.Complete.ColoringProper
import CompCert4Lean.Allocator.Complete.ErrorsOnly
import CompCert4Lean.Allocator.Complete.ColorabilityProof
import CompCert4Lean.Allocator.Complete.ColoringInvariants

/-!
# Colours respect register classes

`findColoring_classRespecting`: an unfixed variable coloured with a machine register gets a
register of its class. The select phase draws a node's register from the pool of its class
(`nodeClass`), coalescing never changes classes and only joins same-class nodes
(`ColoringInvariants.ClassInv`), and an uncoloured variable outside the graph gets the head of
its class's pool.
-/

namespace CompCert4Lean.Allocator.Complete.LTLReady

open CompCert4Lean.Allocator.Complete Common.AST Backend.Locations X86.Machregs ColoringSound

/-- Unfixed variables coloured with a register get one of their class. -/
def ClassRespecting (f : XFunction) (c : Coloring) : Prop :=
  ∀ x register, x < f.variables.size → (variableInfo f x).fixed = none →
    locOf c x = .R register → machineClass register = registerClass (variableInfo f x).type


theorem machineClass_le (register : mreg) : machineClass register ≤ 1 := by
  cases register <;> decide

theorem mem_available {context : AllocationContext} {registers : List mreg} {register : mreg}
    (h : register ∈ available context registers) : register ∈ registers :=
  (List.mem_filter.1 h).1

theorem class_of_preferred {context : AllocationContext} {classId : Nat} {register : mreg}
    (hc : classId = 0 ∨ classId = 1) (h : register ∈ preferredRegisters context classId) :
    machineClass register = classId := by
  have h := mem_available h
  rcases hc with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte, integerPreferred] at h
    exact (by decide : ∀ r ∈ _, machineClass r = _) _ h
  · simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, floatRegisters] at h
    exact (by decide : ∀ r ∈ _, machineClass r = _) _ h

theorem class_of_remaining {context : AllocationContext} {classId : Nat} {register : mreg}
    (hc : classId = 0 ∨ classId = 1) (h : register ∈ remainingRegisters context classId) :
    machineClass register = classId := by
  have h := mem_available h
  rcases hc with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte, integerRemaining] at h
    exact (by decide : ∀ r ∈ _, machineClass r = _) _ h
  · simp at h

theorem class_of_pool {context : AllocationContext} {classId : Nat} {register : mreg}
    (hc : classId = 0 ∨ classId = 1) (h : register ∈ registerPool context classId) :
    machineClass register = classId := by
  rcases List.mem_append.1 h with h | h
  · exact class_of_preferred hc h
  · exact class_of_remaining hc h

theorem registerClass_cases (type : typ) : registerClass type = 0 ∨ registerClass type = 1 := by
  cases type <;> simp [registerClass]

theorem nodeClass_cases (f : XFunction) (g : Interference) (x : Nat) :
    nodeClass f g x = 0 ∨ nodeClass f g x = 1 ∨ nodeClass f g x = 2 := by
  unfold nodeClass
  split
  · rename_i register _
    have := machineClass_le register; omega
  · split
    · exact Or.inr (Or.inr rfl)
    · rcases registerClass_cases (variableInfo f x).type with h | h <;> simp [h]

theorem Outcome.ite' {allowed : List String} {α : Type} {Q : α → Prop} {c : Prop} [Decidable c]
    {x y : Except String α} (hx : Outcome allowed Q x) (hy : Outcome allowed Q y) :
    Outcome allowed Q (if c then x else y) := by
  split
  · exact hx
  · exact hy

/-- Index-counted loops over `List.range'`. -/
theorem Outcome.forIn_range' {allowed : List String} {β : Type} (I : Nat → β → Prop)
    (f : Nat → β → Except String (ForInStep β)) :
    ∀ (count start : Nat) (init : β), I start init →
      (∀ i b, start ≤ i → i < start + count → I i b →
        Outcome allowed (fun step => ∃ next, step = .yield next ∧ I (i + 1) next) (f i b)) →
      Outcome allowed (I (start + count)) (ForIn.forIn (List.range' start count) init f)
  | 0, start, init, h, _ => by
      simp only [List.range'_zero, List.forIn_nil, Nat.add_zero]
      exact Outcome.pure h
  | count + 1, start, init, h, hf => by
      rw [List.range'_succ, List.forIn_cons]
      refine Outcome.bind (hf start init (Nat.le_refl _) (by omega) h) fun step hstep => ?_
      obtain ⟨next, rfl, hnext⟩ := hstep
      have := Outcome.forIn_range' I f count (start + 1) next hnext fun i b h1 h2 hb =>
        hf i b (by omega) (by omega) hb
      rw [show start + (count + 1) = start + 1 + count by omega]
      exact this

/-- Colours set by the select phase have the node's class. -/
def ColorsOK (f : XFunction) (g : Interference) (colors : Array (Option loc)) : Prop :=
  ∀ i register, colors[i]? = some (some (.R register)) → machineClass register = nodeClass f g i

theorem colorsOK_set {f : XFunction} {g : Interference} {colors : Array (Option loc)}
    (h : ColorsOK f g colors) (index : Nat) (location : loc)
    (hl : ∀ register, location = .R register → machineClass register = nodeClass f g index) :
    ColorsOK f g (colors.set! index (some location)) := by
  intro i register hi
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hi
  split at hi
  · rename_i heq
    split at hi
    · cases hi; subst heq; exact hl register rfl
    · cases hi
  · exact h i register hi

theorem colorsOK_initial (f : XFunction) (g : Interference) :
    ColorsOK f g (f.variables.map Variable.fixed) := by
  intro i register hi
  rw [Array.getElem?_map] at hi
  cases hv : f.variables[i]? with
  | none => rw [hv] at hi; cases hi
  | some v =>
      rw [hv] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      unfold nodeClass variableInfo
      rw [hv]
      simp [hi]

/-- Each final location of a register has its variable's node class, or the variable's type
class. -/
def LocsOK (f : XFunction) (g : Interference) (parents : Array Nat) (locations : Array loc) : Prop :=
  ∀ j register, locations[j]? = some (.R register) →
    machineClass register = nodeClass f g (rangeRoot parents j) ∨
      machineClass register = registerClass (variableInfo f j).type

theorem assignColors_classes (context : AllocationContext) (f : XFunction) (state : ColoringState)
    (c : Coloring) (h : assignColors context f state = .ok c) :
    c.locations.size = f.variables.size ∧ ∀ j register, c.locations[j]? = some (.R register) →
      machineClass register = nodeClass f state.graph (rangeRoot state.parents j) ∨
        machineClass register = registerClass (variableInfo f j).type := by
  have hout : Outcome colorMessages (fun c : Coloring => c.locations.size = f.variables.size ∧
      LocsOK f state.graph state.parents c.locations)
      (assignColors context f state) := by
    unfold assignColors
    refine Outcome.bind (Outcome.forIn (fun s : Array (Option loc) × Array Nat =>
        ColorsOK f state.graph s.1) _ _ _ (colorsOK_initial f state.graph)
      fun index _ s hs => ?_) fun s hs => ?_
    · dsimp only
      split
      · rename_i register hfind
        have hmem := List.mem_of_find?_eq_some hfind
        have hcls : machineClass register = nodeClass f state.graph index := by
          rcases nodeClass_cases f state.graph index with h0 | h0 | h0
          · rw [h0] at hmem ⊢
            simp only [beq_iff_eq] at hmem
            rcases List.mem_append.1 hmem with hmem | hmem
            · rcases List.mem_append.1 hmem with hmem | hmem
              · exact class_of_preferred (Or.inl rfl) (List.mem_of_mem_drop hmem)
              · exact class_of_preferred (Or.inl rfl) (List.mem_of_mem_take hmem)
            · exact class_of_remaining (Or.inl rfl) (by simpa using hmem)
          · rw [h0] at hmem ⊢
            simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hmem
            rcases List.mem_append.1 hmem with hmem | hmem
            · rcases List.mem_append.1 hmem with hmem | hmem
              · exact class_of_preferred (Or.inr rfl) (List.mem_of_mem_drop hmem)
              · exact class_of_preferred (Or.inr rfl) (List.mem_of_mem_take hmem)
            · exact class_of_remaining (Or.inr rfl) (by simpa using hmem)
          · rw [h0] at hmem; simp at hmem
        simp only [pure_bind]
        refine Outcome.ite' ?_ ?_ <;>
          exact Outcome.pure (colorsOK_set hs index (.R register) fun r hr => by
            cases hr; exact hcls)
      · split
        · exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [colorMessages]))
            fun _ h => h.elim
        · simp only [pure_bind]
          refine Outcome.pure (colorsOK_set hs index _ fun r hr => ?_)
          exfalso
          generalize hre : List.findSome? _ _ = reused at hr
          cases reused with
          | none =>
              obtain ⟨d, hd⟩ := Colorability.lowestSlot_isStack
                (List.filterMap (fun neighbor => s.1[rangeRoot state.parents neighbor]?.join)
                  (Std.TreeSet.toList (state.graph.adjacency[index]?.getD ∅)))
                (classSlotType (classTypes f state.parents) f index)
              simp only [Option.getD_none] at hr
              rw [hd] at hr; cases hr
          | some l =>
              obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hre
              simp only [Option.getD_some] at hr
              subst hr
              split at ha
              · split at ha <;> cases ha
              · cases ha
    · dsimp only
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      refine Outcome.bind (Outcome.forIn_range' (fun i (locations : Array loc) =>
          locations.size = i ∧ LocsOK f state.graph state.parents locations) _ _ _ _ ⟨rfl, ?_⟩
        fun i locations _ _ hl => ?_) fun result hresult => ?_
      · intro j register hj; simp at hj
      · have hpush : ∀ location, (∀ register, location = .R register →
            machineClass register = nodeClass f state.graph (rangeRoot state.parents i) ∨
              machineClass register = registerClass (variableInfo f i).type) →
            (locations.push location).size = i + 1 ∧
              LocsOK f state.graph state.parents (locations.push location) := by
          intro location hloc
          refine ⟨by simp [hl.1], fun j register hj => ?_⟩
          rw [Array.getElem?_push] at hj
          split at hj
          · rename_i hji
            cases hj
            rw [hji, hl.1]
            exact hloc register rfl
          · exact hl.2 j register hj
        split
        · rename_i location hcolor
          refine ⟨_, rfl, hpush location fun register hr => Or.inl ?_⟩
          subst hr
          cases hc : s.1[rangeRoot state.parents i]? with
          | none => rw [hc] at hcolor; cases hcolor
          | some o =>
              rw [hc] at hcolor
              simp only [Option.join_some] at hcolor
              subst hcolor
              exact hs _ _ hc
        · split
          · exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [colorMessages]))
              fun _ h => h.elim
          · split
            · rename_i register hhead
              refine ⟨_, rfl, hpush _ fun r hr => Or.inr ?_⟩
              cases hr
              exact class_of_pool (registerClass_cases _) (List.mem_of_head? hhead)
            · exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [colorMessages]))
                fun _ h => h.elim
      · exact ⟨by simpa using hresult.1, hresult.2⟩
  exact hout.of_ok h

/-- **Class respect.** An unfixed variable coloured with a machine register gets a register of
its type's class. -/
theorem findColoring_classRespecting (configuration : Config.CompilerConfig)
    (context : AllocationContext) (f : XFunction) (liveness : Liveness) (c : Coloring)
    (h : findColoring configuration context f liveness = .ok c) : ClassRespecting f c := by
  unfold findColoring at h
  have hci := ColoringInvariants.classInv_colorWorklists context f
    (buildInterference configuration f liveness) _ (initialColoring_work context f _)
    (ColoringInvariants.classInv_initial context f _)
  obtain ⟨hsize, hlocs⟩ := assignColors_classes context f _ c h
  intro x register hx hfix hloc
  have hr := hlocs x register (by simp [← hloc, locOf, Array.getElem?_eq_getElem (show x < c.locations.size by omega)])
  rcases hr with hr | hr
  · rw [hci.cls, ColoringInvariants.rangeRoot_closed
      (fun y => nodeClass f (buildInterference configuration f liveness) y =
        nodeClass f (buildInterference configuration f liveness) x) _
      (fun y hy => by rw [hci.link, hy]) x rfl] at hr
    unfold nodeClass at hr
    rw [hfix] at hr
    dsimp only at hr
    split at hr
    · have := machineClass_le register; omega
    · exact hr
  · exact hr

end CompCert4Lean.Allocator.Complete.LTLReady
