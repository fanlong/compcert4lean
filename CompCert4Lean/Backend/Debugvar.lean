import CompCert4Lean.Backend.Conventions
import CompCert4Lean.Backend.Linear
import CompCert4Lean.Backend.Locations
import CompCert4Lean.Common.AST
import CompCert4Lean.Common.Errors
import CompCert4Lean.Foundation.Numbers
import CompCert4Lean.Lib.Iteration
import CompCert4Lean.Lib.Maps
import CompCert4Lean.X86.Conventions1

/-!
# Debug-variable live-range analysis

Definition-bearing translation of CompCert's `backend/Debugvar.v`.  The
caller-save set is obtained from the explicit immutable compiler
configuration used by the translated x86 conventions.
-/

namespace CompCert4Lean.Backend.Debugvar

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.Conventions
open CompCert4Lean.Backend.Linear
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.X86.Conventions1
open CompCert4Lean.X86.Machregs

private abbrev CompilerConfig := CompCert4Lean.Config.CompilerConfig
private abbrev positive := CompCert4Lean.Foundation.Numbers.Rocq.Coq.positive
private abbrev RocqString :=
  CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string
private abbrev Sumbool := CompCert4Lean.Foundation.Logic.Support.Sumbool

private def mregDecEq : DecidableEq mreg := by
  intro x y
  cases x <;> cases y <;>
    first
    | exact isTrue rfl
    | exact isFalse (by intro h; cases h)

private def slotDecEq : DecidableEq slot := by
  intro x y
  cases x <;> cases y <;>
    first
    | exact isTrue rfl
    | exact isFalse (by intro h; cases h)

private def locDecEq : DecidableEq loc
  | .R r1, .R r2 =>
      match mregDecEq r1 r2 with
      | .isTrue h => .isTrue (congrArg R h)
      | .isFalse h => .isFalse (by
          intro heq
          cases heq
          exact h rfl)
  | .R _, .S _ _ _ => .isFalse (by intro h; cases h)
  | .S _ _ _, .R _ => .isFalse (by intro h; cases h)
  | .S sl1 ofs1 ty1, .S sl2 ofs2 ty2 =>
      match slotDecEq sl1 sl2 with
      | .isFalse h => .isFalse (by
          intro heq
          cases heq
          exact h rfl)
      | .isTrue hs =>
          match (inferInstance : Decidable (ofs1 = ofs2)) with
          | .isFalse h => .isFalse (by
              intro heq
              cases heq
              exact h rfl)
          | .isTrue ho =>
              match (inferInstance : Decidable (ty1 = ty2)) with
              | .isFalse h => .isFalse (by
                  intro heq
                  cases heq
                  exact h rfl)
              | .isTrue ht => .isTrue (by
                  subst sl2
                  subst ofs2
                  subst ty2
                  rfl)

private instance : DecidableEq mreg := mregDecEq
private instance : DecidableEq slot := slotDecEq
private instance : DecidableEq loc := locDecEq

private abbrev pos2 : positive := PArith.BinPos.Pos.of_nat 2
private abbrev pos3 : positive := PArith.BinPos.Pos.of_nat 3
private abbrev pos4 : positive := PArith.BinPos.Pos.of_nat 4

/-! ## Safe debug expressions and availability states -/

def safe_builtin_arg {A : Type} (a : builtin_arg A) : Prop :=
  match a with
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ => True
  | .BA_splitlong hi lo => safe_builtin_arg hi ∧ safe_builtin_arg lo
  | _ => False

def debuginfo : Type := { a : builtin_arg loc // safe_builtin_arg a }

def normalize_debug_1 (a : builtin_arg loc) : Option debuginfo :=
  match a with
  | .BA x => some ⟨.BA x, True.intro⟩
  | .BA_int n => some ⟨.BA_int n, True.intro⟩
  | .BA_long n => some ⟨.BA_long n, True.intro⟩
  | .BA_float n => some ⟨.BA_float n, True.intro⟩
  | .BA_single n => some ⟨.BA_single n, True.intro⟩
  | .BA_splitlong (.BA hi) (.BA lo) =>
      some ⟨.BA_splitlong (.BA hi) (.BA lo), And.intro True.intro True.intro⟩
  | _ => none

def normalize_debug (l : List (builtin_arg loc)) : Option debuginfo :=
  match l with
  | [] => none
  | a :: rest =>
      match a with
      | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ =>
          match normalize_debug rest with
          | some i => some i
          | none => normalize_debug_1 a
      | _ => normalize_debug_1 a

def avail : Type := List (ident × debuginfo)

def set_state (v : ident) (i : debuginfo) (s : avail) : avail :=
  match s with
  | [] => [(v, i)]
  | (v', i') :: rest =>
      match PArith.BinPos.Pos.compare v v' with
      | .Eq => (v, i) :: rest
      | .Lt => (v, i) :: s
      | .Gt => (v', i') :: set_state v i rest

def remove_state (v : ident) (s : avail) : avail :=
  match s with
  | [] => []
  | (v', i') :: rest =>
      match PArith.BinPos.Pos.compare v v' with
      | .Eq => rest
      | .Lt => s
      | .Gt => (v', i') :: remove_state v rest

def set_debug_info (v : ident) (info : List (builtin_arg loc)) (s : avail) : avail :=
  match normalize_debug info with
  | some a => set_state v a s
  | none => remove_state v s

def arg_no_overlap (a : builtin_arg loc) (l : loc) : Bool :=
  match a with
  | .BA l' =>
      match Loc.diff_dec l' l with
      | .left _ => true
      | .right _ => false
  | .BA_splitlong hi lo => arg_no_overlap hi l && arg_no_overlap lo l
  | _ => true

def kill (l : loc) (s : avail) : avail :=
  s.filter (fun vi => arg_no_overlap vi.2.1 l)

def kill_res (r : builtin_res mreg) (s : avail) : avail :=
  match r with
  | .BR r => kill (.R r) s
  | .BR_none => s
  | .BR_splitlong hi lo => kill_res hi (kill_res lo s)

def arg_preserved (cfg : CompilerConfig) (a : builtin_arg loc) : Bool :=
  match a with
  | .BA (.R r) =>
      !(destroyed_at_call cfg).any (fun r' => decide (r = r'))
  | .BA (.S _ _ _) => true
  | .BA_splitlong hi lo => arg_preserved cfg hi && arg_preserved cfg lo
  | _ => true

def kill_at_call (cfg : CompilerConfig) (s : avail) : avail :=
  s.filter (fun vi => arg_preserved cfg vi.2.1)

private def locEq (x y : loc) : Sumbool (x = y) (x ≠ y) :=
  match locDecEq x y with
  | .isTrue h => .left h
  | .isFalse h => .right h

def eq_arg (a1 a2 : builtin_arg loc) : Sumbool (a1 = a2) (a1 ≠ a2) :=
  CompCert4Lean.Common.AST.eq_builtin_arg locEq a1 a2

def eq_debuginfo (i1 i2 : debuginfo) : Sumbool (i1 = i2) (i1 ≠ i2) := by
  match eq_arg i1.1 i2.1 with
  | .left h =>
      exact .left (by
        cases i1 with
        | mk a ha =>
          cases i2 with
          | mk b hb =>
            cases h
            rfl)
  | .right h =>
      exact .right (by
        intro heq
        exact h (congrArg Subtype.val heq))

def join : avail → avail → avail
  | [], _ => []
  | _ :: _, [] => []
  | (v1, i1) :: rest1, (v2, i2) :: rest2 =>
      match PArith.BinPos.Pos.compare v1 v2 with
      | .Eq =>
          match eq_debuginfo i1 i2 with
          | .left _ => (v1, i1) :: join rest1 rest2
          | .right _ => join rest1 rest2
      | .Lt => join rest1 ((v2, i2) :: rest2)
      | .Gt => join ((v1, i1) :: rest1) rest2
termination_by s1 s2 => s1.length + s2.length

private def debuginfoDecEq : DecidableEq debuginfo := by
  intro x y
  match eq_debuginfo x y with
  | .left h => exact .isTrue h
  | .right h => exact .isFalse h

private def availDecEq : DecidableEq avail
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro h; cases h)
  | _ :: _, [] => .isFalse (by intro h; cases h)
  | (v1, i1) :: rest1, (v2, i2) :: rest2 =>
      match CompCert4Lean.Lib.Coqlib.peq v1 v2 with
      | .left hv =>
          match debuginfoDecEq i1 i2 with
          | .isTrue hi =>
              match availDecEq rest1 rest2 with
              | .isTrue hr => .isTrue (by cases hv; cases hi; cases hr; rfl)
              | .isFalse hr => .isFalse (by
                  intro h
                  apply hr
                  cases hv
                  cases hi
                  exact congrArg List.tail h)
          | .isFalse hi => .isFalse (by
              intro h
              cases h
              exact hi rfl)
      | .right hv => .isFalse (by
          intro h
          cases h
          exact hv rfl)

def eq_state (s1 s2 : avail) : Sumbool (s1 = s2) (s1 ≠ s2) :=
  match availDecEq s1 s2 with
  | .isTrue h => .left h
  | .isFalse h => .right h

def top : avail := []

def labelmap : Type := PTree.t avail × Bool

def get_label (lbl : label) (lm : labelmap) : Option avail :=
  PTree.get lbl lm.1

def update_label (lbl : label) (s1 : avail) (lm : labelmap) : labelmap × avail :=
  match get_label lbl lm with
  | none => ((PTree.set lbl s1 lm.1, true), s1)
  | some s2 =>
      let s := join s1 s2
      match eq_state s s2 with
      | .left _ => (lm, s2)
      | .right _ => ((PTree.set lbl s lm.1, true), s)

def update_labels (lbls : List label) (s : avail) (lm : labelmap) : labelmap :=
  match lbls with
  | [] => lm
  | lbl1 :: rest => update_labels rest s (update_label lbl1 s lm).1

/-! ## Classification and transfer -/

def is_debug_setvar (ef : external_function) : Option ident :=
  match ef with
  | .EF_debug k txt _ =>
      if h : k = pos2 then some txt else none
  | _ => none

def is_builtin_debug_setvar (i : instruction) : Option ident :=
  match i with
  | .Lbuiltin ef _ .BR_none => is_debug_setvar ef
  | _ => none

def transfer (cfg : CompilerConfig) (lm : labelmap) (before : Option avail)
    (i : instruction) : labelmap × Option avail :=
  match before with
  | none =>
      match i with
      | .Llabel lbl => (lm, get_label lbl lm)
      | _ => (lm, none)
  | some s =>
      match i with
      | .Lgetstack _ _ _ rd => (lm, some (kill (.R rd) s))
      | .Lsetstack _ sl ofs ty => (lm, some (kill (.S sl ofs ty) s))
      | .Lop _ _ dst => (lm, some (kill (.R dst) s))
      | .Lload _ _ _ dst => (lm, some (kill (.R dst) s))
      | .Lstore _ _ _ _ => (lm, before)
      | .Lcall _ _ => (lm, some (kill_at_call cfg s))
      | .Ltailcall _ _ => (lm, none)
      | .Lbuiltin ef args res =>
          let s' :=
            match is_debug_setvar ef with
            | some v => set_debug_info v args s
            | none => s
          (lm, some (kill_res res s'))
      | .Llabel lbl =>
          let r := update_label lbl s lm
          (r.1, some r.2)
      | .Lgoto lbl =>
          let r := update_label lbl s lm
          (r.1, none)
      | .Lcond _ _ lbl =>
          let r := update_label lbl s lm
          (r.1, before)
      | .Ljumptable _ lbls => (update_labels lbls s lm, none)
      | .Lreturn => (lm, none)

def ana_code (cfg : CompilerConfig) (lm : labelmap) (before : Option avail)
    (c : code) : labelmap :=
  match c with
  | [] => lm
  | i :: rest =>
      let r := transfer cfg lm before i
      ana_code cfg r.1 r.2 rest

def ana_iter (cfg : CompilerConfig) (c : code) (lm : labelmap) : Sum labelmap labelmap :=
  let lm' := ana_code cfg (lm.1, false) (some top) c
  if lm'.2 then .inr lm' else .inl lm

/-! ## Termination of the analysis

CompCert iterates `ana_iter` under a fuel budget (`PrimIter.iterate`, kept
below as `ana_function_fuel`) and fails when it runs out. Here the same
rounds are iterated by well-founded recursion. A round asks for another
round only if it changed a label's state, and every change either gives a
state to a label that had none or replaces a state by a strictly shorter
`join`. So the pair (labels of the code without a state, total length of
their states) decreases lexicographically. `fuel_eq` shows the result is the
one the fuel-bounded iteration returns whenever that iteration finishes.
-/

namespace Termination


open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-! ## The labels an analysis round can update -/

def instrLabels : instruction → List positive
  | .Llabel l | .Lgoto l | .Lcond _ _ l => [l]
  | .Ljumptable _ ls => ls
  | _ => []

def codeLabels : List instruction → List positive
  | [] => []
  | i :: c => instrLabels i ++ codeLabels c

/-! ## Measure: labels without a state, then total state length -/

def unsetCount (L : List positive) (m : PTree.t avail) : Nat :=
  (L.filter fun l => (PTree.get l m).isNone).length

def stateLength (L : List positive) (m : PTree.t avail) : Nat :=
  (L.map fun l => match PTree.get l m with
    | none => 0
    | some s => (s : List (ident × debuginfo)).length).sum

def LexLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
def LexLe (a b : Nat × Nat) : Prop := LexLt a b ∨ a = b

theorem lexLe_refl (a : Nat × Nat) : LexLe a a := .inr rfl

theorem lexLt_of_lt_le {a b c : Nat × Nat} (h1 : LexLt a b) (h2 : LexLe b c) : LexLt a c := by
  rcases h2 with h2 | rfl
  · unfold LexLt at *; omega
  · exact h1

theorem lexLt_of_le_lt {a b c : Nat × Nat} (h1 : LexLe a b) (h2 : LexLt b c) : LexLt a c := by
  rcases h1 with h1 | rfl
  · unfold LexLt at *; omega
  · exact h2

theorem lexLe_trans {a b c : Nat × Nat} (h1 : LexLe a b) (h2 : LexLe b c) : LexLe a c := by
  rcases h1 with h1 | rfl
  · exact .inl (lexLt_of_lt_le h1 h2)
  · exact h2

def μ (L : List positive) (m : PTree.t avail) : Nat × Nat := (unsetCount L m, stateLength L m)

theorem get_set (lbl l : positive) (x : avail) (m : PTree.t avail) :
    PTree.get l (PTree.set lbl x m) = if l = lbl then some x else PTree.get l m := by
  rw [show PTree.get l (PTree.set lbl x m) = _ from PTree.gsspec_proof l lbl x m]
  cases CompCert4Lean.Lib.Coqlib.peq l lbl <;> simp_all

/-- Setting a label that had no state removes it from the unset count. -/
theorem unset_set_fresh (lbl : positive) (x : avail) (m : PTree.t avail) (hnone : PTree.get lbl m = none) :
    ∀ L : List positive, unsetCount L (PTree.set lbl x m) ≤ unsetCount L m ∧
      (lbl ∈ L → unsetCount L (PTree.set lbl x m) < unsetCount L m)
  | [] => ⟨Nat.le_refl _, fun h => nomatch h⟩
  | l :: L => by
      obtain ⟨ih1, ih2⟩ := unset_set_fresh lbl x m hnone L
      unfold unsetCount at *
      simp only [get_set] at ih1 ih2 ⊢
      by_cases hl : l = lbl
      · subst hl
        simp only [List.filter_cons, hnone, ite_true, Option.isNone_some, Option.isNone_none,
          Bool.false_eq_true, ite_false, List.length_cons]
        exact ⟨by omega, fun _ => by omega⟩
      · simp only [List.filter_cons, hl, ite_false]
        split
        · simp only [List.length_cons]
          refine ⟨by omega, fun h => ?_⟩
          cases h with
          | head => exact absurd rfl hl
          | tail _ h => have := ih2 h; omega
        · refine ⟨ih1, fun h => ?_⟩
          cases h with
          | head => exact absurd rfl hl
          | tail _ h => exact ih2 h

/-- Replacing a state by a shorter one keeps the unset count and lowers the
total length. -/
theorem set_shorter (lbl : positive) (x s2 : avail) (m : PTree.t avail) (hs2 : PTree.get lbl m = some s2)
    (hlen : (x : List (ident × debuginfo)).length < (s2 : List (ident × debuginfo)).length) :
    ∀ L : List positive, unsetCount L (PTree.set lbl x m) = unsetCount L m ∧
      stateLength L (PTree.set lbl x m) ≤ stateLength L m ∧
      (lbl ∈ L → stateLength L (PTree.set lbl x m) < stateLength L m)
  | [] => ⟨rfl, Nat.le_refl _, fun h => nomatch h⟩
  | l :: L => by
      obtain ⟨ih1, ih2, ih3⟩ := set_shorter lbl x s2 m hs2 hlen L
      unfold unsetCount stateLength at *
      simp only [get_set] at ih1 ih2 ih3 ⊢
      by_cases hl : l = lbl
      · subst hl
        simp only [List.filter_cons, List.map_cons, List.sum_cons, ite_true, hs2,
          Option.isNone_some, Bool.false_eq_true, ite_false]
        exact ⟨ih1, by omega, fun _ => by omega⟩
      · simp only [List.filter_cons, List.map_cons, List.sum_cons, hl, ite_false]
        refine ⟨by split <;> simp [ih1], by omega, fun h => ?_⟩
        cases h with
        | head => exact absurd rfl hl
        | tail _ h => have := ih3 h; omega

/-! ## `join` only shrinks the state it is joined into -/

theorem join_sublist : ∀ (s1 s2 : avail),
    List.Sublist (join s1 s2 : List (ident × debuginfo)) (s2 : List (ident × debuginfo))
  | [], s2 => by rw [join.eq_1]; exact List.nil_sublist _
  | _ :: _, [] => by rw [join.eq_2]; exact List.Sublist.refl _
  | (v1, i1) :: rest1, (v2, i2) :: rest2 => by
      rw [join.eq_3]
      split
      · rename_i hc
        have hv : v1 = v2 := (PArith.BinPos.Pos.compare_eq_iff v1 v2).mp hc
        split
        · rename_i h _
          subst hv; subst h
          exact (join_sublist rest1 rest2).cons_cons _
        · exact (join_sublist rest1 rest2).cons _
      · exact join_sublist rest1 _
      · exact (join_sublist _ rest2).cons _
termination_by s1 s2 => s1.length + s2.length

/-! ## A round never increases the measure, and strictly lowers it if it
changes anything -/

/-- `r` is no larger than `st`, and if `r` reports a change then `st` did or
the measure dropped. -/
def Prog (L : List positive) (r st : labelmap) : Prop :=
  LexLe (μ L r.1) (μ L st.1) ∧ (r.2 = true → st.2 = true ∨ LexLt (μ L r.1) (μ L st.1))

theorem prog_refl (L : List positive) (st : labelmap) : Prog L st st :=
  ⟨lexLe_refl _, fun h => .inl h⟩

theorem prog_trans {L : List positive} {a b c : labelmap} (h1 : Prog L a b) (h2 : Prog L b c) :
    Prog L a c := by
  refine ⟨lexLe_trans h1.1 h2.1, fun ha => ?_⟩
  rcases h1.2 ha with hb | hlt
  · rcases h2.2 hb with hc | hlt2
    · exact .inl hc
    · exact .inr (lexLt_of_le_lt h1.1 hlt2)
  · exact .inr (lexLt_of_lt_le hlt h2.1)

theorem update_label_prog (L : List positive) (lbl : positive) (hl : lbl ∈ L) (s : avail) (lm : labelmap) :
    Prog L (update_label lbl s lm).1 lm := by
  unfold update_label get_label
  split
  · rename_i hnone
    have := unset_set_fresh lbl s lm.1 hnone L
    have hlt : LexLt (μ L (PTree.set lbl s lm.1)) (μ L lm.1) := .inl (this.2 hl)
    exact ⟨.inl hlt, fun _ => .inr hlt⟩
  · rename_i s2 hs2
    dsimp only
    split
    · exact prog_refl L lm
    · rename_i hne _
      have hsub := join_sublist s s2
      have hlen : (join s s2 : List (ident × debuginfo)).length <
          (s2 : List (ident × debuginfo)).length := by
        exact Nat.lt_of_le_of_ne hsub.length_le (fun heq => hne (hsub.eq_of_length heq))
      have := set_shorter lbl (join s s2) s2 lm.1 hs2 hlen L
      have hlt : LexLt (μ L (PTree.set lbl (join s s2) lm.1)) (μ L lm.1) :=
        .inr ⟨this.1, this.2.2 hl⟩
      exact ⟨.inl hlt, fun _ => .inr hlt⟩

theorem update_labels_prog (L : List positive) :
    ∀ (lbls : List positive), (∀ l ∈ lbls, l ∈ L) → ∀ (s : avail) (lm : labelmap),
      Prog L (update_labels lbls s lm) lm
  | [], _, _, lm => prog_refl L lm
  | l :: rest, hl, s, lm =>
      prog_trans (update_labels_prog L rest (fun x hx => hl x (List.mem_cons_of_mem _ hx)) s _)
        (update_label_prog L l (hl l List.mem_cons_self) s lm)

theorem transfer_prog (cfg) (L : List positive) (lm : labelmap) (before : Option avail)
    (i : instruction) (hi : ∀ l ∈ instrLabels i, l ∈ L) :
    Prog L (transfer cfg lm before i).1 lm := by
  cases before with
  | none => cases i <;> exact prog_refl L lm
  | some s =>
      cases i with
      | Llabel lbl => exact update_label_prog L lbl (hi lbl List.mem_cons_self) s lm
      | Lgoto lbl => exact update_label_prog L lbl (hi lbl List.mem_cons_self) s lm
      | Lcond _ _ lbl => exact update_label_prog L lbl (hi lbl List.mem_cons_self) s lm
      | Ljumptable _ lbls => exact update_labels_prog L lbls hi s lm
      | _ => exact prog_refl L lm

theorem ana_code_prog (cfg) (L : List positive) :
    ∀ (c : List instruction), (∀ l ∈ codeLabels c, l ∈ L) → ∀ (lm : labelmap) (before : Option avail),
      Prog L (ana_code cfg lm before c) lm
  | [], _, lm, _ => prog_refl L lm
  | i :: rest, hc, lm, before => by
      simp only [ana_code]
      exact prog_trans
        (ana_code_prog cfg L rest (fun l hl => hc l (List.mem_append_right _ hl)) _ _)
        (transfer_prog cfg L lm before i (fun l hl => hc l (List.mem_append_left _ hl)))

/-- Each round that asks for another round lowers the measure. -/
theorem ana_iter_decr (cfg) (c : code) (a a' : labelmap) (h : ana_iter cfg c a = .inr a') :
    LexLt (μ (codeLabels c) a'.1) (μ (codeLabels c) a.1) := by
  unfold ana_iter at h
  dsimp only at h
  split at h
  · rename_i hflag
    cases h
    have := ana_code_prog cfg (codeLabels c) c (fun l hl => hl) (a.1, false) (some top)
    rcases this.2 hflag with hfalse | hlt
    · cases hfalse
    · exact hlt
  · cases h

/-! ## The well-founded iteration -/

def ord (c : code) (a' a : labelmap) : Prop :=
  Prod.Lex (· < ·) (· < ·) (μ (codeLabels c) a'.1) (μ (codeLabels c) a.1)

theorem ord_wf (c : code) : WellFounded (ord c) :=
  InvImage.wf (fun a : labelmap => μ (codeLabels c) a.1)
    (WellFoundedRelation.wf (α := Nat × Nat))

theorem ana_iter_ord (cfg) (c : code) (a a' : labelmap) (h : ana_iter cfg c a = .inr a') :
    ord c a' a := by
  rcases ana_iter_decr cfg c a a' h with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h1
  · unfold ord
    rw [show (μ (codeLabels c) a'.1) = ((μ (codeLabels c) a'.1).1, (μ (codeLabels c) a'.1).2) from rfl,
      show (μ (codeLabels c) a.1) = ((μ (codeLabels c) a.1).1, (μ (codeLabels c) a.1).2) from rfl, h1]
    exact Prod.Lex.right _ h2

/-- The analysis by well-founded iteration of the same round function. -/
def iterate (cfg : CompCert4Lean.Config.CompilerConfig) (c : code) (lm : labelmap) : labelmap :=
  CompCert4Lean.Lib.Iteration.WfIter.iterate labelmap labelmap (ana_iter cfg c) (ord c) (ord_wf c)
    (ana_iter_ord cfg c) lm

theorem iterate_unfold (cfg) (c : code) (lm : labelmap) :
    iterate cfg c lm = match ana_iter cfg c lm with
      | .inl b => b
      | .inr lm' => iterate cfg c lm' := by
  unfold iterate CompCert4Lean.Lib.Iteration.WfIter.iterate
  rw [CompCert4Lean.Lib.Wfsimpl.unroll_Fix]
  unfold CompCert4Lean.Lib.Iteration.WfIter.iterate_F CompCert4Lean.Lib.Iteration.WfIter.step_info
  split
  · rename_i b hb _
    rw [hb]
  · rename_i next _
    cases next with
    | mk a' ha' =>
        simp only [ha'.1]

/-- Wherever the fuel-bounded analysis finishes, the well-founded one returns
the same label map. -/
theorem iterNat_eq (cfg) (c : code) :
    ∀ (n : Nat) (lm r : labelmap),
      CompCert4Lean.Lib.Iteration.PrimIter.iterNat labelmap labelmap (ana_iter cfg c) n lm = some r →
      iterate cfg c lm = r
  | 0, _, _, h => by simp [CompCert4Lean.Lib.Iteration.PrimIter.iterNat] at h
  | n + 1, lm, r, h => by
      rw [iterate_unfold]
      simp only [CompCert4Lean.Lib.Iteration.PrimIter.iterNat] at h
      split at h
      · rename_i b hb; rw [hb]; cases h; rfl
      · rename_i lm' hlm'; rw [hlm']; exact iterNat_eq cfg c n lm' r h

theorem fuel_eq (cfg) (c : code) (lm r : labelmap)
    (h : CompCert4Lean.Lib.Iteration.PrimIter.iterate labelmap labelmap (ana_iter cfg c) lm = some r) :
    iterate cfg c lm = r := by
  rw [CompCert4Lean.Lib.Iteration.PrimIter.iterate_eq_iterateNative] at h
  exact iterNat_eq cfg c _ lm r h

end Termination

/-- CompCert's fuel-bounded analysis. -/
def ana_function_fuel (cfg : CompilerConfig) (f : function) : Option labelmap :=
  CompCert4Lean.Lib.Iteration.PrimIter.iterate labelmap labelmap
    (ana_iter cfg f.fn_code)
    (PTree.empty _, false)

/-- The analysis, iterated to its fixpoint without fuel. -/
def ana_function (cfg : CompilerConfig) (f : function) : Option labelmap :=
  some (Termination.iterate cfg f.fn_code (PTree.empty _, false))

theorem ana_function_fuel_eq (cfg : CompilerConfig) (f : function) (lm : labelmap)
    (h : ana_function_fuel cfg f = some lm) : ana_function cfg f = some lm :=
  congrArg some (Termination.fuel_eq cfg f.fn_code _ lm h)

theorem ana_function_isSome (cfg : CompilerConfig) (f : function) :
    (ana_function cfg f).isSome = true := rfl

/-! ## Code transformation -/

def diff : avail → avail → avail
  | [], _ => []
  | (v1, i1) :: rest1, [] => (v1, i1) :: rest1
  | (v1, i1) :: rest1, (v2, i2) :: rest2 =>
      match PArith.BinPos.Pos.compare v1 v2 with
      | .Eq =>
          match eq_debuginfo i1 i2 with
          | .left _ => diff rest1 rest2
          | .right _ => (v1, i1) :: diff rest1 rest2
      | .Lt => (v1, i1) :: diff rest1 ((v2, i2) :: rest2)
      | .Gt => diff ((v1, i1) :: rest1) rest2
termination_by s1 s2 => s1.length + s2.length

def delta_state (before after : Option avail) : avail × avail :=
  match before, after with
  | none, none => ([], [])
  | some b, none => (b, [])
  | none, some a => ([], a)
  | some b, some a => (diff b a, diff a b)

def add_start_range (vi : ident × debuginfo) (c : code) : code :=
  let (v, i) := vi
  .Lbuiltin (.EF_debug pos3 v []) [i.1] .BR_none :: c

def add_end_range (vi : ident × debuginfo) (c : code) : code :=
  let (v, _) := vi
  .Lbuiltin (.EF_debug pos4 v []) [] .BR_none :: c

def add_delta_ranges (before after : Option avail) (c : code) : code :=
  let (killed, born) := delta_state before after
  killed.foldr add_end_range (born.foldr add_start_range c)

def skip_debug_setvar (cfg : CompilerConfig) (lm : labelmap) (before : Option avail)
    (c : code) : Option avail :=
  match c with
  | [] => before
  | i :: rest =>
      match is_builtin_debug_setvar i with
      | some _ =>
          let r := transfer cfg lm before i
          skip_debug_setvar cfg lm r.2 rest
      | none => before

def transf_code (cfg : CompilerConfig) (lm : labelmap) (before : Option avail)
    (c : code) : code :=
  match c with
  | [] => []
  | .Lgoto lbl1 :: .Llabel lbl2 :: rest =>
      let after := get_label lbl2 lm
      .Lgoto lbl1 :: .Llabel lbl2 ::
        add_delta_ranges before after (transf_code cfg lm after rest)
  | i :: rest =>
      let r := transfer cfg lm before i
      let after := skip_debug_setvar cfg lm r.2 rest
      i :: add_delta_ranges before after (transf_code cfg lm after rest)

private def bytesToString : List UInt8 → RocqString
  | [] => .EmptyString
  | byte :: rest => .String byte (bytesToString rest)

private def analysisDivergesText : RocqString :=
  bytesToString [68, 101, 98, 117, 103, 118, 97, 114, 58, 32, 97, 110, 97, 108,
    121, 115, 105, 115, 32, 100, 105, 118, 101, 114, 103, 101, 115]

def transf_function (cfg : CompilerConfig) (f : function) : res function :=
  match ana_function cfg f with
  | none => Error (msg analysisDivergesText)
  | some lm =>
      OK
        { fn_sig := f.fn_sig
          fn_stacksize := f.fn_stacksize
          fn_code := transf_code cfg lm (some top) f.fn_code }

def transf_fundef (cfg : CompilerConfig) (fd : fundef) : res fundef :=
  CompCert4Lean.Common.AST.transf_partial_fundef (transf_function cfg) fd

def transf_program (cfg : CompilerConfig) (p : program) : res program :=
  CompCert4Lean.Common.AST.transform_partial_program (transf_fundef cfg) p

end CompCert4Lean.Backend.Debugvar
