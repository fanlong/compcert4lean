import CompCert4Lean.Backend.RTLtypingComplete
import CompCert4Lean.Backend.RTLSupportedOps

/-!
# RTL type inference assigns `Tany32` only where the code asks for it

The unifier of `Common.Unityping` gives a variable either a type that some
`set` recorded or the default (`Tint` for RTL); moves only copy recorded
types. So if every type `type_function` records avoids `Tany32`, the inferred
environment does (`type_function_noAny32`). `type_instr` records the types of
operations, addressings, chunks, conditions and signatures, so it suffices
that the function has no `Many32` chunk and no `Osel` on `Tany32`
(`RTLSupportedOps.NoUnsupportedOps`) and that no signature it types against
has an `Xany32` argument or (where it is recorded) result (`SigsNA`).
-/

namespace CompCert4Lean.Backend.RTLtypingNoAny32

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Common.Unityping
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Backend.RTLSupportedOps
open CompCert4Lean.X86.Op

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-! ## The unifier records only the types it is given -/

namespace Avoid

variable {T : TYPE_ALGEBRA} (P : T.t → Prop)

/-- Every type recorded in `e` satisfies `P`. -/
def Avoids (e : UniSolver.typenv T) : Prop :=
  ∀ x ty, PTree.get x e.te_typ = some ty → P ty

theorem initial : Avoids P (UniSolver.initial T) := by
  intro x ty h
  exact nomatch h.symm.trans (PTree.gempty _ x)

variable {P}

theorem setTree {e : UniSolver.typenv T} {x ty} (l : List UniSolver.constraint) (h : Avoids P e)
    (hty : P ty) : Avoids P { te_typ := PTree.set x ty e.te_typ, te_equ := l } := by
  intro y t hy
  change PTree.get y (PTree.set x ty e.te_typ) = some t at hy
  rw [PTree.gsspec_proof] at hy
  split at hy
  · cases hy; exact hty
  · exact h y t hy

theorem set {e e' : UniSolver.typenv T} {x ty} (h : Avoids P e) (hty : P ty)
    (hs : UniSolver.set T e x ty = .OK e') : Avoids P e' := by
  unfold UniSolver.set at hs
  split at hs
  · cases hs; exact setTree _ h hty
  · split at hs
    · cases hs; exact h
    · cases hs

theorem set_list : ∀ {e e' : UniSolver.typenv T} {xs tys}, Avoids P e → (∀ t ∈ tys, P t) →
    UniSolver.set_list T e xs tys = .OK e' → Avoids P e'
  | e, e', [], [], h, _, hs => by simp [UniSolver.set_list] at hs; subst hs; exact h
  | e, e', _ :: _, _ :: _, h, ht, hs => by
      simp only [UniSolver.set_list] at hs
      split at hs
      · cases hs
      · rename_i e1 h1
        exact set_list (set h (ht _ (List.mem_cons_self ..)) h1)
          (fun t hm => ht t (List.mem_cons_of_mem _ hm)) hs
  | _, _, [], _ :: _, _, _, hs | _, _, _ :: _, [], _, _, hs => by
      simp [UniSolver.set_list] at hs

theorem move {e e' : UniSolver.typenv T} {r1 r2 b} (h : Avoids P e)
    (hm : UniSolver.move T e r1 r2 = .OK (b, e')) : Avoids P e' := by
  unfold UniSolver.move at hm
  split at hm
  · cases hm; exact h
  · split at hm
    · cases hm; exact h
    · rename_i h1 _
      cases hm; exact setTree _ h (h _ _ h1)
    · rename_i h2
      cases hm; exact setTree _ h (h _ _ h2)
    · split at hm
      · cases hm; exact h
      · cases hm

theorem solve_rec : ∀ (q : List UniSolver.constraint) {e e' : UniSolver.typenv T} {c c'},
    Avoids P e → UniSolver.solve_rec T e c q = .OK (e', c') → Avoids P e'
  | [], e, e', c, c', h, hs => by
      simp only [UniSolver.solve_rec] at hs
      cases hs; exact h
  | (r1, r2) :: q, e, e', c, c', h, hs => by
      simp only [UniSolver.solve_rec] at hs
      split at hs
      · cases hs
      · rename_i b e1 h1
        exact solve_rec q (move h h1) hs

theorem solve_constraints {e e' : UniSolver.typenv T} (h : Avoids P e)
    (hs : UniSolver.solve_constraints T e = .OK e') : Avoids P e' :=
  UniSolver.solve_constraints_ind T
    (fun e r => Avoids P e → ∀ e', r = .OK e' → Avoids P e')
    (fun _ _ _ h _ hr => by cases hr; exact h)
    (fun e _ hrec ih h e' hr => ih (solve_rec (e := { te_typ := e.te_typ, te_equ := [] }) _ h hrec) e' hr)
    (fun _ _ _ _ _ hr => by cases hr) e h e' hs

theorem solve (hd : P T.default) {e : UniSolver.typenv T} {te} (h : Avoids P e)
    (hs : UniSolver.solve T e = .OK te) : ∀ x, P (te x) := by
  unfold UniSolver.solve at hs
  split at hs
  · cases hs
  · rename_i e' he
    cases hs
    intro x
    simp only [UniSolver.makeassign]
    split
    · exact solve_constraints h he _ _ ‹_›
    · exact hd

end Avoid

/-! ## The types RTL typing records -/

/-- Not `Tany32`. -/
abbrev NA (t : typ) : Prop := t ≠ .Tany32

abbrev Av (e : S.typenv) : Prop := Avoid.Avoids (T := RTLtypes.algebra) NA e

theorem na_tptr : NA Tptr := by
  simp [Tptr, CompCert4Lean.X86_64.Archi.ptr64]

theorem na_proj {t : xtype} (h : xtypeNA t = true) : NA (proj_xtype t) := by
  cases t <;> simp_all [xtypeNA, proj_xtype, na_tptr]

theorem na_projs {l : List xtype} (h : l.all xtypeNA = true) : ∀ t ∈ l.map proj_xtype, NA t := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  exact na_proj (List.all_eq_true.mp h x hx)

theorem na_chunk {c : memory_chunk} (h : chunkOK c = true) : NA (type_of_chunk c) := by
  cases c <;> simp_all [chunkOK, type_of_chunk]

theorem na_addressing (addr : addressing) : ∀ t ∈ type_of_addressing addr, NA t := by
  cases addr <;> simp [type_of_addressing, type_of_addressing_gen, na_tptr]

theorem na_condition (c : condition) : ∀ t ∈ type_of_condition c, NA t := by
  cases c <;> simp [type_of_condition]

theorem na_operation {op : operation} (h : opOK op = true) :
    (∀ t ∈ (type_of_operation op).1, NA t) ∧ NA (type_of_operation op).2 := by
  cases op
  case Osel c ty =>
    simp only [opOK] at h
    have hty : NA ty := by cases ty <;> simp_all
    refine ⟨?_, hty⟩
    intro t ht
    simp only [type_of_operation, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact hty
    · exact hty
    · exact na_condition c t ht
  case Olea addr =>
    exact ⟨fun t ht => by cases addr <;> simp_all [type_of_operation, type_of_addressing32,
      type_of_addressing_gen], by simp [type_of_operation]⟩
  case Oleal addr =>
    exact ⟨fun t ht => by cases addr <;> simp_all [type_of_operation, type_of_addressing64,
      type_of_addressing_gen], by simp [type_of_operation]⟩
  case Ocmp c =>
    exact ⟨fun t ht => na_condition c t (by simpa [type_of_operation] using ht),
      by simp [type_of_operation]⟩
  all_goals simp_all [type_of_operation, na_tptr]

theorem av_set {e e' : S.typenv} {x ty} (h : Av e) (hty : NA ty) (hs : S.set e x ty = .OK e') :
    Av e' := Avoid.set h hty hs

theorem av_set_list {e e' : S.typenv} {xs tys} (h : Av e) (hty : ∀ t ∈ tys, NA t)
    (hs : S.set_list e xs tys = .OK e') : Av e' := Avoid.set_list h hty hs

theorem av_move {e e' : S.typenv} {r1 r2 b} (h : Av e) (hs : S.move e r1 r2 = .OK (b, e')) :
    Av e' := Avoid.move h hs

theorem av_ros {e e' : S.typenv} {ros} (h : Av e) (hs : type_ros e ros = .OK e') : Av e' := by
  cases ros with
  | inl r => exact av_set h na_tptr hs
  | inr _ => cases hs; exact h

theorem av_expect {e e' : S.typenv} {t1 t2} (h : Av e) (hs : type_expect e t1 t2 = .OK e') :
    Av e' := by
  unfold type_expect at hs
  split at hs
  · cases hs; exact h
  · cases hs

theorem av_barg {e e' : S.typenv} {a : builtin_arg reg} {ty} (h : Av e) (hty : NA ty)
    (hs : type_builtin_arg e a ty = .OK e') : Av e' := by
  cases a <;> simp only [type_builtin_arg] at hs
  case BA r => exact av_set h hty hs
  all_goals exact av_expect h hs

theorem av_bargs : ∀ {e e' : S.typenv} {args : List (builtin_arg reg)} {tys : List typ},
    Av e → (∀ t ∈ tys, NA t) → type_builtin_args e args tys = .OK e' → Av e'
  | e, e', [], [], h, _, hs => by simp [type_builtin_args] at hs; subst hs; exact h
  | e, e', a :: args, t :: tys, h, hty, hs => by
      simp only [type_builtin_args] at hs
      split at hs
      · cases hs
      · rename_i e1 h1
        exact av_bargs (av_barg h (hty t (List.mem_cons_self ..)) h1)
          (fun t' hm => hty t' (List.mem_cons_of_mem _ hm)) hs
  | _, _, [], _ :: _, _, _, hs | _, _, _ :: _, [], _, _, hs => by
      simp [type_builtin_args] at hs

theorem av_bres {e e' : S.typenv} {res : builtin_res reg} {ty} (h : Av e)
    (hty : ∀ r, res = .BR r → NA ty) (hs : type_builtin_res e res ty = .OK e') : Av e' := by
  cases res <;> simp only [type_builtin_res] at hs
  case BR r => exact av_set h (hty r rfl) hs
  all_goals exact av_expect h hs

/-! ## The signatures an RTL function is typed against -/

/-- The arguments of a builtin that RTL typing checks avoid `Xany32`. -/
def builtinNA : external_function → Bool
  | .EF_annot .. | .EF_debug .. => true
  | ef => (ef_sig ef).sig_args.all xtypeNA

/-- The result of a builtin avoids `Xany32` if it is a register. -/
def builtinResNA (ef : external_function) : builtin_res reg → Bool
  | .BR _ => xtypeNA (ef_sig ef).sig_res
  | _ => true

/-- The signature types that typing `i` records avoid `Xany32`, except for builtin
results (`BuiltinResNA`). -/
def instrNA : instruction → Bool
  | .Icall sg _ _ _ _ => sigNA sg
  | .Itailcall sg _ _ => sigNA sg
  | .Ibuiltin ef _ _ _ => builtinNA ef
  | _ => true

/-- No signature an RTL function is typed against has an `Xany32` where typing records it:
neither its own nor that of a call, tail call or builtin argument. -/
def SigsNA (f : function) : Prop :=
  sigNA f.fn_sig = true ∧ ∀ pc i, PTree.get pc f.fn_code = some i → instrNA i = true

/-- No builtin of `f` has a register result whose declared type is `Xany32`. -/
def BuiltinResNA (f : function) : Prop :=
  ∀ pc ef args res s, PTree.get pc f.fn_code = some (.Ibuiltin ef args res s) →
    builtinResNA ef res = true

theorem av_instr (cfg : Cfg) (f : function) {e e' : S.typenv} {i : instruction}
    (hsig : sigNA f.fn_sig = true) (hok : instrOK i = true) (hna : instrNA i = true)
    (hres : ∀ ef args res s, i = .Ibuiltin ef args res s → builtinResNA ef res = true) (h : Av e)
    (ht : type_instr cfg f e i = .OK e') : Av e' := by
  cases i with
  | Inop s =>
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · cases ht; exact h
  | Iop op args res s =>
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · split at ht
        · split at ht
          · split at ht
            · cases ht
            · cases ht; exact av_move h ‹_›
          · cases ht
        · have hop := na_operation (op := op) hok
          revert ht
          generalize type_of_operation op = p at hop
          obtain ⟨targs, tres⟩ := p
          intro ht
          split at ht
          · cases ht
          · exact av_set (av_set_list h hop.1 ‹_›) hop.2 ht
  | Iload chunk addr args dst s =>
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · exact av_set (av_set_list h (na_addressing addr) ‹_›) (na_chunk hok) ht
  | Istore chunk addr args src s =>
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · exact av_set (av_set_list h (na_addressing addr) ‹_›) (na_chunk hok) ht
  | Icall sg ros args res s =>
      simp only [instrNA, sigNA, Bool.and_eq_true] at hna
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · rename_i e1 h1
          split at ht
          · cases ht
          · rename_i e2 h2
            exact av_set (av_set_list (av_ros h h1) (na_projs hna.1) h2) (na_proj hna.2) ht
  | Itailcall sg ros args =>
      simp only [instrNA, sigNA, Bool.and_eq_true] at hna
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · rename_i e1 h1
        split at ht
        · cases ht
        · rename_i e2 h2
          have := av_set_list (av_ros h h1) (na_projs hna.1) h2
          split at ht
          · split at ht
            · cases ht; exact this
            · cases ht
          · cases ht
  | Ibuiltin ef args res s =>
      have hr := hres ef args res s rfl
      simp only [instrNA] at hna
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · rename_i e1 h1
          refine av_bres ?_ (fun r hr' => by subst hr'; exact na_proj (by simpa [builtinResNA] using hr)) ht
          revert h1
          split
          · intro h1; cases h1; exact h
          · intro h1; cases h1; exact h
          · rename_i hne1 hne2
            intro h1
            refine av_bargs h (na_projs ?_) h1
            have := hna
            unfold builtinNA at this
            split at this
            · exact absurd rfl (hne1 _ _ _)
            · exact absurd rfl (hne2 _ _ _)
            · exact this
  | Icond cond args s1 s2 =>
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · exact av_set_list h (na_condition cond) ht
  | Ijumptable arg tbl =>
      simp only [type_instr] at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · rename_i e1 h1
          split at ht
          · cases ht; exact av_set h (by decide) h1
          · cases ht
  | Ireturn r =>
      cases r with
      | none =>
          simp only [type_instr] at ht
          split at ht
          · cases ht; exact h
          · cases ht
      | some r =>
          simp only [sigNA, Bool.and_eq_true] at hsig
          simp only [type_instr] at ht
          split at ht
          · cases ht
          · exact av_set h (na_proj hsig.2) ht

theorem av_code (cfg : Cfg) (f : function) (hok : RTLSupportedOps.NoUnsupportedOps f)
    (hna : SigsNA f) (hres : BuiltinResNA f) {e e' : S.typenv} (h : Av e) (ht : type_code cfg f e = .OK e') : Av e' := by
  unfold type_code at ht
  refine CompCert4Lean.Lib.Maps.PTree_Properties.fold_rec_proof _ _ _
    (fun _ (re : res S.typenv) => ∀ e', re = OK e' → Av e') _ _ ?_ ?_ ?_ e' ht
  · intro _ _ _ _ h
    exact h
  · intro e' he; cases he; exact h
  · intro _ a k v _ hk ih e' he
    cases a with
    | Error _ => cases he
    | OK e1 =>
        simp only at he
        split at he
        · cases he
        · rename_i e2 h2
          cases he
          exact av_instr cfg f hna.1 (hok k v hk) (hna.2 k v hk)
            (fun ef args res s he => hres k ef args res s (he ▸ hk)) (ih e1 rfl) h2

/-- **RTL typing gives no register `Tany32`** when the function has no `Many32` chunk, no
`Osel` on `Tany32`, and no `Xany32` in the signatures it is typed against. -/
theorem type_function_noAny32 (cfg : Cfg) (f : function) {env : regenv}
    (hok : RTLSupportedOps.NoUnsupportedOps f) (hna : SigsNA f) (hres : BuiltinResNA f)
    (h : type_function cfg f = .OK env) : ∀ r, env r ≠ .Tany32 := by
  unfold type_function at h
  split at h
  · cases h
  · rename_i e1 h1
    have a1 := av_code cfg f hok hna hres (Avoid.initial _) h1
    split at h
    · cases h
    · rename_i e2 h2
      have hs := hna.1
      simp only [sigNA, Bool.and_eq_true] at hs
      have a2 := av_set_list a1 (na_projs hs.1) h2
      split at h
      · cases h
      · rename_i te h3
        have hte := Avoid.solve (T := RTLtypes.algebra) (P := NA) (show Tint ≠ Tany32 by decide) a2 h3
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; exact hte

end CompCert4Lean.Backend.RTLtypingNoAny32
