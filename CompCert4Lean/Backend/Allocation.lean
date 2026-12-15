import CompCert4Lean.Backend.AllocationBounds

/-!
# Validated register allocation

Definition-bearing translation of CompCert's `backend/Allocation.v`, second
part: the backward analysis, the entry-point check and the checker.  The
equations and `transfer` are in `Backend/AllocationTransfer.lean`.

`complete` selects the analysis. The default pipeline (`false`) runs CompCert's
fuel-bounded Kildall solver, as on `main`, and rejects the function if it runs
out of fuel. The completeness pipeline (`true`, `--allocator=complete`) runs the
same solver to its fixpoint by well-founded recursion (`analyzeWF`, project work
in `Backend/AllocationBounds.lean`), which always succeeds. Everything else is
shared.
-/

namespace CompCert4Lean.Backend.Allocation

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Logic.Support
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Kildall
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op

private abbrev CompilerConfig := CompCert4Lean.Config.CompilerConfig
private abbrev regenv := CompCert4Lean.Backend.RTLtyping.regenv
private instance : DecidableEq mreg := mregDecEq
private instance : DecidableEq slot := slotDecEq
private instance : DecidableEq loc := locDecEq

private def boolOfSumbool {P Q : Prop} : Sumbool P Q → Bool
  | .left _ => true
  | .right _ => false

private def bytesToString :
    List UInt8 → CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string
  | [] => .EmptyString
  | b :: bs => .String b (bytesToString bs)

private def invalidAllocationAtEntryText := bytesToString
  [105, 110, 118, 97, 108, 105, 100, 32, 114, 101, 103, 105, 115, 116, 101,
   114, 32, 97, 108, 108, 111, 99, 97, 116, 105, 111, 110, 32, 97, 116, 32,
   101, 110, 116, 114, 121, 32, 112, 111, 105, 110, 116]

private def allocationAnalysisDivergesText := bytesToString
  [97, 108, 108, 111, 99, 97, 116, 105, 111, 110, 32, 97, 110, 97, 108, 121,
   115, 105, 115, 32, 100, 105, 118, 101, 114, 103, 101, 115]

/-- The backward analysis: CompCert's fuel-bounded solver, or with `complete` the
fuel-free `analyzeWF`. -/
def analyze (complete : Bool) (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) : Option (PMap.t (res eqs)) :=
  if complete then analyzeWF cfg f env bsh
  else
    Backward_Dataflow_Solver.fixpoint_allnodes analysisLattice NodeSetBackward
      bsh successors_block_shape (transfer cfg f env bsh)

theorem analyze_isSome (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) : (analyze true cfg f env bsh).isSome = true := rfl

def compat_entry : List reg → List (rpair loc) → eqs → Bool
  | [], [], _ => true
  | r :: rs, .One l :: ls, e => compat_left r l e && compat_entry rs ls e
  | r :: rs, .Twolong hi lo :: ls, e =>
      compat_left2 r hi lo e && compat_entry rs ls e
  | _, _, _ => false

def check_entrypoints_aux (cfg : CompilerConfig) (rtl : RTL.function)
    (ltl : LTL.function) (env : regenv) (e1 : eqs) : Option Unit :=
  match pair_entrypoints rtl ltl with
  | none => none
  | some mv =>
      match track_moves env mv e1 with
      | none => none
      | some e2 =>
          if compat_entry rtl.fn_params
                (CompCert4Lean.Backend.Conventions.loc_parameters cfg rtl.fn_sig) e2 &&
              can_undef destroyed_at_function_entry e2 &&
              boolOfSumbool (zeq rtl.fn_stacksize ltl.fn_stacksize) &&
              boolOfSumbool (signature_eq rtl.fn_sig ltl.fn_sig) then
            some ()
          else none

def check_entrypoints (cfg : CompilerConfig) (rtl : RTL.function)
    (ltl : LTL.function) (env : regenv) (bsh : PTree.t block_shape)
    (a : PMap.t (res eqs)) : res Unit :=
  match transfer cfg rtl env bsh rtl.fn_entrypoint (PMap.get rtl.fn_entrypoint a) with
  | Error m => Error m
  | OK e1 =>
      match check_entrypoints_aux cfg rtl ltl env e1 with
      | none => Error (msg invalidAllocationAtEntryText)
      | some _ => OK ()

def check_function (complete : Bool) (cfg : CompilerConfig) (rtl : RTL.function)
    (ltl : LTL.function) (env : regenv) : res Unit :=
  let bsh := pair_codes rtl ltl
  match analyze complete cfg rtl env bsh with
  | none => Error (msg allocationAnalysisDivergesText)
  | some a => check_entrypoints cfg rtl ltl env bsh a

abbrev RegallocOracle := RTL.function → res LTL.function

def regalloc (oracle : RegallocOracle) (f : RTL.function) : res LTL.function :=
  oracle f

def transf_function (complete : Bool) (cfg : CompilerConfig) (oracle : RegallocOracle)
    (f : RTL.function) : res LTL.function :=
  match CompCert4Lean.Backend.RTLtyping.type_function cfg f with
  | Error m => Error m
  | OK env =>
      match regalloc oracle f with
      | Error m => Error m
      | OK tf =>
          match check_function complete cfg f tf env with
          | Error m => Error m
          | OK _ => OK tf

def transf_fundef (complete : Bool) (cfg : CompilerConfig) (oracle : RegallocOracle)
    (fd : RTL.fundef) : res LTL.fundef :=
  CompCert4Lean.Common.AST.transf_partial_fundef (transf_function complete cfg oracle) fd

def transf_program (complete : Bool) (cfg : CompilerConfig) (oracle : RegallocOracle)
    (p : RTL.program) : res LTL.program :=
  CompCert4Lean.Common.AST.transform_partial_program
    (transf_fundef complete cfg oracle) p

namespace EqSet

theorem elements_between_iff_proof : elements_between_iff := by
  intro above below habove hbelow x s
  change Raw.InT x (raw_elements_between above below s.this) ↔
    Raw.InT x s.this ∧ above x = true ∧ below x = true
  constructor
  · intro hx
    have hsubset : ∀ m : Raw.tree, Raw.InT x (raw_elements_between above below m) →
        Raw.InT x m := by
      intro m
      induction m with
      | Leaf => intro h; exact False.elim ((Raw.In_leaf_iff x).mp h)
      | Node height left value right left_ih right_ih =>
          change Raw.InT x (if above value = true then
            if below value = true then
              Raw.join (raw_elements_between above below left) value
                (raw_elements_between above below right)
            else raw_elements_between above below left
          else raw_elements_between above below right) → _
          split
          next habove_value =>
            split
            next hbelow_value =>
              intro h
              rcases (Raw.join_spec
                (raw_elements_between above below left) value
                (raw_elements_between above below right) x).mp h with h | h | h
              · exact .IsRoot height left right value h
              · exact .InLeft height left right value (left_ih h)
              · exact .InRight height left right value (right_ih h)
            next =>
              intro h
              exact .InLeft height left right value (left_ih h)
          next =>
            intro h
            exact .InRight height left right value (right_ih h)
    have hprops : ∀ m : Raw.tree, Raw.InT x (raw_elements_between above below m) →
        above x = true ∧ below x = true := by
      intro m
      induction m with
      | Leaf => intro h; exact False.elim ((Raw.In_leaf_iff x).mp h)
      | Node height left value right left_ih right_ih =>
          change Raw.InT x (if above value = true then
            if below value = true then
              Raw.join (raw_elements_between above below left) value
                (raw_elements_between above below right)
            else raw_elements_between above below left
          else raw_elements_between above below right) → _
          split
          next habove_value =>
            split
            next hbelow_value =>
              intro h
              rcases (Raw.join_spec
                (raw_elements_between above below left) value
                (raw_elements_between above below right) x).mp h with h | h | h
              · exact ⟨habove value x (Or.inl (E.eq_sym x value h)) habove_value,
                  hbelow value x (Or.inl (E.eq_sym x value h)) hbelow_value⟩
              · exact left_ih h
              · exact right_ih h
            next => exact left_ih
          next => exact right_ih
    exact ⟨hsubset s.this hx, (hprops s.this hx).1, (hprops s.this hx).2⟩
  · rintro ⟨hx, habove_x, hbelow_x⟩
    have hmem : ∀ (m : Raw.tree), Raw.bst m → ∀ x,
        above x = true → below x = true → Raw.InT x m →
        Raw.InT x (raw_elements_between above below m) := by
      intro m hm
      induction hm with
      | BSLeaf =>
          intro x _ _ hxin
          exact False.elim ((Raw.In_leaf_iff x).mp hxin)
      | BSNode height value left right hleft hright hlt hgt left_ih right_ih =>
          intro x habove_x hbelow_x hxin
          change Raw.InT x (if above value = true then
            if below value = true then
              Raw.join (raw_elements_between above below left) value
                (raw_elements_between above below right)
            else raw_elements_between above below left
          else raw_elements_between above below right)
          cases hvalue_above : above value with
          | false =>
              rw [Raw.In_node_iff] at hxin
              cases hxin with
              | inl hxin_left =>
                  have hcontra : above value = true :=
                    habove x value (Or.inr (hlt x hxin_left)) habove_x
                  rw [hvalue_above] at hcontra
                  cases hcontra
              | inr hxin =>
                  cases hxin with
                  | inl hxin_eq =>
                      have hcontra : above value = true :=
                        habove x value (Or.inl hxin_eq) habove_x
                      rw [hvalue_above] at hcontra
                      cases hcontra
                  | inr hxin_right => exact right_ih x habove_x hbelow_x hxin_right
          | true =>
              cases hvalue_below : below value with
              | false =>
                  rw [Raw.In_node_iff] at hxin
                  cases hxin with
                  | inl hxin_left => exact left_ih x habove_x hbelow_x hxin_left
                  | inr hxin =>
                      cases hxin with
                      | inl hxin_eq =>
                          have hcontra : below value = true :=
                            hbelow x value (Or.inl hxin_eq) hbelow_x
                          rw [hvalue_below] at hcontra
                          cases hcontra
                      | inr hxin_right =>
                          have hcontra : below value = true :=
                            hbelow x value (Or.inr (hgt x hxin_right)) hbelow_x
                          rw [hvalue_below] at hcontra
                          cases hcontra
              | true =>
                  apply (Raw.join_spec
                    (raw_elements_between above below left) value
                    (raw_elements_between above below right) x).mpr
                  rw [Raw.In_node_iff] at hxin
                  rcases hxin with hxin | hxin | hxin
                  · exact Or.inr (Or.inl (left_ih x habove_x hbelow_x hxin))
                  · exact Or.inl hxin
                  · exact Or.inr (Or.inr (right_ih x habove_x hbelow_x hxin))
    exact hmem s.this s.is_ok.ok x habove_x hbelow_x hx

end EqSet

namespace EqSet

theorem mem_between_2_proof : mem_between_2 := by
  intro above below habove hbelow x s hx habove_x hbelow_x
  exact CompCert4Lean.Lib.FSetAVLplus.Make.mem_between_2 E above below habove
    hbelow x s hx habove_x hbelow_x

end EqSet

namespace EqSet

private theorem raw_for_all_between_1_aux :
    ∀ (pred above below : elt → Bool),
      PredCompat pred → AboveMonotone above → BelowMonotone below →
      ∀ (m : Raw.tree), Raw.bst m → ∀ x,
        raw_for_all_between pred above below m = true →
          Raw.InT x m → above x = true → below x = true → pred x = true := by
  intro pred above below hpred habove hbelow m hm
  induction hm with
  | BSLeaf =>
      intro x _ hx _ _
      exact False.elim ((Raw.In_leaf_iff x).mp hx)
  | BSNode height value left right hleft hright hlt hgt left_ih right_ih =>
      intro x hfa hx habove_x hbelow_x
      change (if above value = true then
        if below value = true then
          raw_for_all_between pred above below left && pred value &&
            raw_for_all_between pred above below right
        else raw_for_all_between pred above below left
      else raw_for_all_between pred above below right) = true at hfa
      cases hvalue_above : above value with
      | false =>
          simp [hvalue_above] at hfa
          rw [Raw.In_node_iff] at hx
          rcases hx with hx_left | hx_value | hx_right
          · have hcontra : above value = true :=
              habove x value (Or.inr (hlt x hx_left)) habove_x
            rw [hvalue_above] at hcontra
            cases hcontra
          · have hcontra : above value = true :=
              habove x value (Or.inl hx_value) habove_x
            rw [hvalue_above] at hcontra
            cases hcontra
          · exact right_ih x hfa hx_right habove_x hbelow_x
      | true =>
          cases hvalue_below : below value with
          | false =>
              simp [hvalue_above, hvalue_below] at hfa
              rw [Raw.In_node_iff] at hx
              rcases hx with hx_left | hx_value | hx_right
              · exact left_ih x hfa hx_left habove_x hbelow_x
              · have hcontra : below value = true :=
                  hbelow x value (Or.inl hx_value) hbelow_x
                rw [hvalue_below] at hcontra
                cases hcontra
              · have hcontra : below value = true :=
                  hbelow x value (Or.inr (hgt x hx_right)) hbelow_x
                rw [hvalue_below] at hcontra
                cases hcontra
          | true =>
              simp [hvalue_above, hvalue_below] at hfa
              have hfa' :
                  raw_for_all_between pred above below left = true ∧
                    pred value = true ∧
                      raw_for_all_between pred above below right = true := by
                simpa only [Bool.and_eq_true, and_assoc] using hfa
              rcases hfa' with ⟨hleft_fa, hvalue_fa, hright_fa⟩
              rw [Raw.In_node_iff] at hx
              rcases hx with hx_left | hx_value | hx_right
              · exact left_ih x hleft_fa hx_left habove_x hbelow_x
              · simpa [hpred x value hx_value] using hvalue_fa
              · exact right_ih x hright_fa hx_right habove_x hbelow_x

private theorem raw_for_all_between_2_aux :
    ∀ (pred above below : elt → Bool),
      ∀ (m : Raw.tree), Raw.bst m →
        (∀ x, Raw.InT x m → above x = true → below x = true → pred x = true) →
          raw_for_all_between pred above below m = true := by
  intro pred above below m hm
  induction hm with
  | BSLeaf => intro hall; rfl
  | BSNode height value left right hleft hright hlt hgt left_ih right_ih =>
      intro hall
      change (if above value = true then
        if below value = true then
          raw_for_all_between pred above below left && pred value &&
            raw_for_all_between pred above below right
        else raw_for_all_between pred above below left
      else raw_for_all_between pred above below right) = true
      cases hvalue_above : above value with
      | false =>
          simp [hvalue_above]
          apply right_ih
          intro x hx habove_x hbelow_x
          exact hall x (.InRight height left right value hx) habove_x hbelow_x
      | true =>
          cases hvalue_below : below value with
          | false =>
              simp [hvalue_above, hvalue_below]
              apply left_ih
              intro x hx habove_x hbelow_x
              exact hall x (.InLeft height left right value hx) habove_x hbelow_x
          | true =>
              simp only [↓reduceIte]
              rw [Bool.and_eq_true, Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · apply left_ih
                intro x hx habove_x hbelow_x
                exact hall x (.InLeft height left right value hx) habove_x hbelow_x
              · exact hall value (.IsRoot height left right value (E.eq_refl value))
                  hvalue_above hvalue_below
              · apply right_ih
                intro x hx habove_x hbelow_x
                exact hall x (.InRight height left right value hx) habove_x hbelow_x

theorem for_all_between_iff_proof : for_all_between_iff := by
  intro pred above below hpred habove hbelow s
  change raw_for_all_between pred above below s.this = true ↔ _
  constructor
  · intro hfa x hx habove_x hbelow_x
    exact raw_for_all_between_1_aux pred above below hpred habove hbelow
      s.this s.is_ok.ok x hfa hx habove_x hbelow_x
  · intro hall
    exact raw_for_all_between_2_aux pred above below s.this s.is_ok.ok hall

end EqSet

namespace EqSet2

theorem for_all_between_iff_proof : for_all_between_iff := by
  intro pred above below hpred hab hbl s
  constructor
  · intro hraw x hx hax hbx
    have aux : ∀ (m : Raw.tree), Raw.bst m →
        ∀ (x : elt), raw_for_all_between pred above below m = true →
          Raw.InT x m → above x = true → below x = true → pred x = true := by
      intro m hbst
      induction hbst with
      | BSLeaf =>
          intro x hraw hx
          cases hx
      | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
          intro x hraw hx hax hbx
          change CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between
            pred above below (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right) = true at hraw
          rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between.eq_2] at hraw
          split at hraw
          next hav =>
            split at hraw
            next hbv =>
              have hs : (raw_for_all_between pred above below left = true ∧
                  pred value = true) ∧ raw_for_all_between pred above below right = true := by
                simpa only [Bool.and_eq_true] using hraw
              rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
              · exact ihl x hs.1.1 hleftx hax hbx
              · rw [← hpred value x (E.eq_sym x value hxv)]
                exact hs.1.2
              · exact ihr x hs.2 hrightx hax hbx
            next hbv =>
              rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
              · exact ihl x hraw hleftx hax hbx
              · have hbad := hbl x value (Or.inl hxv) hbx
                exact False.elim (hbv hbad)
              · have hbad := hbl x value (Or.inr (hgt x hrightx)) hbx
                exact False.elim (hbv hbad)
          next hav =>
            rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
            · have hbad := hab x value (Or.inr (hlt x hleftx)) hax
              exact False.elim (hav hbad)
            · have hbad := hab x value (Or.inl hxv) hax
              exact False.elim (hav hbad)
            · exact ihr x hraw hrightx hax hbx
    exact aux s.this s.is_ok.ok x hraw hx hax hbx
  · intro h
    have aux : ∀ (m : Raw.tree), Raw.bst m →
        (∀ x, Raw.InT x m → above x = true → below x = true → pred x = true) →
          raw_for_all_between pred above below m = true := by
      intro m hbst
      induction hbst with
      | BSLeaf =>
          intro h
          rfl
      | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
          intro h
          change CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between
            pred above below (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right) = true
          rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between.eq_2]
          split
          next hav =>
            split
            next hbv =>
              simp only [Bool.and_eq_true]
              exact ⟨⟨ihl (fun x hx hax hbx =>
                  h x (.InLeft info left right value hx) hax hbx),
                h value (.IsRoot info left right value (E.eq_refl value)) hav hbv⟩,
                ihr (fun x hx hax hbx =>
                  h x (.InRight info left right value hx) hax hbx)⟩
            next hbv =>
              exact ihl (fun x hx hax hbx =>
                h x (.InLeft info left right value hx) hax hbx)
          next hav =>
            exact ihr (fun x hx hax hbx =>
              h x (.InRight info left right value hx) hax hbx)
    exact aux s.this s.is_ok.ok h

end EqSet2

namespace EqSet2

theorem mem_between_2_proof : mem_between_2 := by
  intro above below hab hbl x s hx hax hbx
  have aux : ∀ (m : Raw.tree), Raw.bst m →
      ∀ (x : elt), Raw.InT x m → above x = true → below x = true →
        raw_mem_between above below m = true := by
    intro m hbst
    induction hbst with
    | BSLeaf =>
        intro x hx
        cases hx
    | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
        intro x hx hax hbx
        change CompCert4Lean.Lib.FSetAVLplus.Make.raw_mem_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right) = true
        rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_mem_between.eq_2]
        split
        next hav =>
          split
          next hbv => rfl
          next hnbv =>
            rw [Raw.In_node_iff] at hx
            rcases hx with hx | hx | hx
            · exact ihl x hx hax hbx
            · have hbv' := hbl x value (Or.inl hx) hbx
              exact False.elim (hnbv hbv')
            · have hbv' := hbl x value (Or.inr (hgt x hx)) hbx
              exact False.elim (hnbv hbv')
        next hnav =>
          rw [Raw.In_node_iff] at hx
          rcases hx with hx | hx | hx
          · have hav' := hab x value (Or.inr (hlt x hx)) hax
            exact False.elim (hnav hav')
          · have hav' := hab x value (Or.inl hx) hax
            exact False.elim (hnav hav')
          · exact ihr x hx hax hbx
  exact aux s.this s.is_ok.ok x hx hax hbx

private theorem eqset2_elements_between_subset
    (above below : elt → Bool) :
    ∀ (m : Raw.tree) (x : elt),
      Raw.InT x (raw_elements_between above below m) → Raw.InT x m := by
  intro m
  induction m with
  | Leaf =>
      intro x hx
      cases hx
  | Node info left value right ihl ihr =>
      intro x hx
      change Raw.InT x
        (CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right)) at hx
      rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between.eq_2] at hx
      split at hx
      next hav =>
        split at hx
        next hbv =>
          rcases (Raw.join_spec
            (raw_elements_between above below left) value
            (raw_elements_between above below right) x).mp hx with hroot | hleft | hright
          · exact .IsRoot info left right value hroot
          · exact .InLeft info left right value (ihl x hleft)
          · exact .InRight info left right value (ihr x hright)
        next hbv => exact .InLeft info left right value (ihl x hx)
      next hav => exact .InRight info left right value (ihr x hx)

private theorem eqset2_elements_between_bounds
    (above below : elt → Bool)
    (hab : AboveMonotone above) (hbl : BelowMonotone below) :
    ∀ (m : Raw.tree) (x : elt),
      Raw.InT x (raw_elements_between above below m) →
        above x = true ∧ below x = true := by
  intro m
  induction m with
  | Leaf =>
      intro x hx
      cases hx
  | Node info left value right ihl ihr =>
      intro x hx
      change Raw.InT x
        (CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right)) at hx
      rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between.eq_2] at hx
      split at hx
      next hav =>
        split at hx
        next hbv =>
          rcases (Raw.join_spec
            (raw_elements_between above below left) value
            (raw_elements_between above below right) x).mp hx with hroot | hleft | hright
          · exact ⟨hab value x (Or.inl (E.eq_sym x value hroot)) hav,
              hbl value x (Or.inl (E.eq_sym x value hroot)) hbv⟩
          · exact ihl x hleft
          · exact ihr x hright
        next hbv => exact ihl x hx
      next hav => exact ihr x hx

private theorem eqset2_elements_between_in
    (above below : elt → Bool)
    (hab : AboveMonotone above) (hbl : BelowMonotone below) :
    ∀ (m : Raw.tree) (x : elt), Raw.bst m → Raw.InT x m →
      above x = true → below x = true →
        Raw.InT x (raw_elements_between above below m) := by
  intro m
  intro x hbst
  induction hbst with
  | BSLeaf =>
      intro hx
      cases hx
  | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
      intro hx hax hbx
      change Raw.InT x
        (CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right))
      rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between.eq_2]
      split
      next hav =>
        split
        next hbv =>
          apply (Raw.join_spec
            (raw_elements_between above below left) value
            (raw_elements_between above below right) x).mpr
          rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
          · exact Or.inr (Or.inl (ihl hleftx hax hbx))
          · exact Or.inl hxv
          · exact Or.inr (Or.inr (ihr hrightx hax hbx))
        next hbv =>
          rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
          · exact ihl hleftx hax hbx
          · have hbad := hbl x value (Or.inl hxv) hbx
            exact False.elim (hbv hbad)
          · have hbad := hbl x value (Or.inr (hgt x hrightx)) hbx
            exact False.elim (hbv hbad)
      next hav =>
        rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
        · have hbad := hab x value (Or.inr (hlt x hleftx)) hax
          exact False.elim (hav hbad)
        · have hbad := hab x value (Or.inl hxv) hax
          exact False.elim (hav hbad)
        · exact ihr hrightx hax hbx

theorem elements_between_iff_proof : elements_between_iff := by
  intro above below hab hbl x s
  change Raw.InT x
      (raw_elements_between above below s.this) ↔
    Raw.InT x s.this ∧ above x = true ∧ below x = true
  constructor
  · intro hx
    exact ⟨eqset2_elements_between_subset above below s.this x hx,
      (eqset2_elements_between_bounds above below hab hbl s.this x hx)⟩
  · rintro ⟨hx, hax, hbx⟩
    exact eqset2_elements_between_in above below hab hbl s.this x s.is_ok.ok hx hax hbx

end EqSet2

namespace DS

theorem law_obligation_proof : law_obligation := by
  constructor
  · constructor
    · intro x
      cases x with
      | OK a => exact EqSet.eq_refl a
      | Error _ => trivial
    · intro x y h
      cases x with
      | OK a =>
          cases y with
          | OK b => exact EqSet.eq_sym a b h
          | Error _ => exact False.elim h
      | Error _ =>
          cases y with
          | OK _ => trivial
          | Error _ => trivial
    · intro x y z hxy hyz
      cases x with
      | Error _ =>
          cases y with
          | Error _ =>
              cases z with
              | Error _ => trivial
              | OK _ =>
                  change False at hyz
                  exact False.elim hyz
          | OK _ =>
              change False at hxy
              exact False.elim hxy
      | OK a =>
          cases y with
          | Error _ =>
              change False at hxy
              exact False.elim hxy
          | OK b =>
              cases z with
              | Error _ =>
                  change False at hyz
                  exact False.elim hyz
              | OK c => exact EqSet.eq_trans a b c hxy hyz
    · intro x y h
      cases x with
      | OK a =>
          cases y with
          | OK b => exact EqSet.equal_2 a b h
          | Error _ =>
              change false = true at h
              cases h
      | Error _ =>
          cases y with
          | OK _ =>
              change false = true at h
              cases h
          | Error _ => trivial
    · intro x y h
      cases x with
      | OK a =>
          cases y with
          | OK b =>
              intro q hq
              exact (h q).mpr hq
          | Error _ => exact False.elim h
      | Error _ => trivial
    · intro x y z hxy hyz
      cases x with
      | Error _ => trivial
      | OK a =>
          cases y with
          | Error _ => exact False.elim hxy
          | OK b =>
              cases z with
              | Error _ => exact False.elim hyz
              | OK c =>
                  intro q hq
                  exact hxy q (hyz q hq)
    · intro x
      cases x with
      | OK a =>
          intro q hq
          exact False.elim (EqSet.empty_1 q hq)
      | Error _ => trivial
    · intro x y
      cases x with
      | OK a =>
          cases y with
          | OK b =>
              intro q hq
              exact EqSet.union_2 a b q hq
          | Error _ => trivial
      | Error _ => trivial
    · intro x y
      cases x with
      | OK a =>
          cases y with
          | OK b =>
              intro q hq
              exact EqSet.union_3 a b q hq
          | Error _ => trivial
      | Error _ => trivial
  · exact CompCert4Lean.Backend.Kildall.NodeSetBackward.law_obligation_proof

end DS

namespace DS

theorem fixpoint_allnodes_solution_proof : ∀ (laws : law_obligation), fixpoint_allnodes_solution laws := by
  intro laws A code successors transf res n instr s hfix hcode hsucc
  exact CompCert4Lean.Backend.Kildall.Backward_Dataflow_Solver.fixpoint_allnodes_solution
    L NodeSetBackward laws.1 laws.2 code successors transf res n instr s hfix hcode hsucc

end DS
