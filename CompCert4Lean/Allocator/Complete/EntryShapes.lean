import CompCert4Lean.Allocator.Complete.EntryObligation
import CompCert4Lean.Allocator.Complete.EntryLayout
import CompCert4Lean.Allocator.Complete.EntryConflicts
import CompCert4Lean.Allocator.Complete.SlotSeparation
import CompCert4Lean.Allocator.Complete.ParMoves

set_option autoImplicit false

/-!
# The entry obligation, shape by shape (completeness plan §5.8)

From E1 (`EntryBlockFacts`), E4 (`EntryLiveRootsFacts`), E7 (`EntryLayoutFacts`), the shared
emitted-move lemma (`ParmoveTrack`) and `SlotBlocks`, `entry_obligation` proves
`BudgetObligation.entry`. The entry moves are a parallel move, a single move, nothing, or (after
a spill round) a reload into a fresh temporary and a spill. In each case the equations at the RTL
entry are `ParSafe` for the emitted moves and every parameter equation renames to the
parameter's location (`entry_finish`).
-/

namespace CompCert4Lean.Allocator.Complete.EntryShapes

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.Locations
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete BudgetAnnotation BudgetObligations XTLFixed ColoringSound ColoringProper
open EntryPremises EntryLayout EntryMoves EntryObligation LivenessSound
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

theorem norepet_nodup {α : Type} : ∀ {l : List α}, CompCert4Lean.Lib.Coqlib.list_norepet l → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, .cons _ h1 h2 => List.nodup_cons.2 ⟨h1, norepet_nodup h2⟩

theorem of_nat_eq {key : Nat} {r : reg} (hk : 0 < key)
    (h : PArith.BinPos.Pos.of_nat key = r) : key = regKey r := by
  subst h
  exact (posToNat_posOfNat hk).symm

theorem of_nat_regKey (r : reg) : PArith.BinPos.Pos.of_nat (regKey r) = r :=
  posOfNat_posToNat r

/-- The facts about one successful trace that the shape cases use. -/
structure Ctx (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) (t : Trace) (eb : EntryBlock cfg f t) : Prop where
  ok : allocateTrace cfg context f = .ok t
  lay : EntryLayout cfg f env t
  e4 : ∀ x ∈ t.liveness.before[eb.successor]?.getD {}, ∀ r ∈ f.fn_params,
    RangeOf t x (regKey r) → x = paramRoot t r
  win : X86_64.Archi.win64 cfg = false
  wt : RTLtyping.wt_function cfg f env
  /- Redundant since `SlotSeparation.trace_slotEdgesSeparated`; kept for existing callers. -/
  slot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {env : RTLtyping.regenv} {t : Trace} {eb : EntryBlock cfg f t}

theorem Ctx.post (C : Ctx cfg context f env t eb) : PostFixpoint t.function t.liveness :=
  (trace_liveness cfg context f t C.ok (SlotSeparation.trace_predWF C.ok)).2.1

theorem Ctx.predWF (C : Ctx cfg context f env t eb) : PredWF t.function :=
  predWF_of_sameCFG
    (trace_liveness cfg context f t C.ok (SlotSeparation.trace_predWF C.ok)).2.2
    (SlotSeparation.trace_predWF C.ok)

theorem Ctx.coloring (C : Ctx cfg context f env t eb) :
    t.coloring.locations.size = t.function.variables.size ∧
      Proper (buildInterference cfg t.function t.liveness) t.coloring ∧
      FixedColored t.coloring ∧ FixedKept t.function t.coloring :=
  TraceConflicts.trace_coloring C.ok

/-- Live at the successor's start means live after the entry block. -/
theorem Ctx.succ_after (C : Ctx cfg context f env t eb) :
    Sub (t.liveness.before[eb.successor]?.getD {}) (t.liveness.after[t.function.entry]?.getD {}) :=
  (C.post _ eb.block eb.block_get).1 _ (by rw [eb.block_successors]; simp)

theorem Ctx.paramRoot_range (C : Ctx cfg context f env t eb) {r : reg} (hr : r ∈ f.fn_params) :
    RangeOf t (paramRoot t r) (regKey r) := by
  obtain ⟨i, hi⟩ := C.lay.params_mapped r hr
  exact ⟨t.parameters, by simp, i, hi, by simp [paramRoot, hi]⟩

/-- A pair's parameter: its index, location, the source's color and the root's only key. -/
theorem Ctx.pair (C : Ctx cfg context f env t eb) {s d : Nat} (hp : (s, d) ∈ eb.pairs) :
    ∃ i, ∃ (hi : i < f.fn_params.length), ∃ l,
      (Conventions.loc_parameters cfg f.fn_sig)[i]? = some (.One l) ∧
      fixedAt t.function.variables s = some l ∧ locOf t.coloring s = l ∧
      d = paramRoot t f.fn_params[i] ∧ ∀ key, RangeOf t d key → key = regKey f.fn_params[i] := by
  obtain ⟨i, hi, l, hl, hfix, hd⟩ := eb.pairs_params (s, d) hp
  obtain ⟨hsz, _, _, hkept⟩ := C.coloring
  have hs : s < t.coloring.locations.size := by
    rw [hsz]
    unfold fixedAt at hfix
    cases hv : t.function.variables[s]? with
    | none => rw [hv] at hfix; cases hfix
    | some _ => exact (Array.getElem?_eq_some_iff.1 hv).1
  have hfix' : (variableInfo t.function s).fixed = some l := by
    unfold fixedAt at hfix; unfold variableInfo
    cases hv : t.function.variables[s]? with
    | none => rw [hv] at hfix; cases hfix
    | some v => rw [hv] at hfix; simpa using hfix
  refine ⟨i, hi, l, hl, hfix, hkept s l hs hfix', hd, fun key hk => ?_⟩
  simp only at hd
  exact rangeOf_functional C.ok hk (hd ▸ C.paramRoot_range (List.getElem_mem hi))

theorem subtype_any64 (ty : typ) : subtype ty .Tany64 = true := by cases ty <;> rfl

theorem type_reg (m : mreg) : Loc.type (.R m) = .Tany64 := by
  cases m <;> rfl

theorem fixed_of_variableInfo {fn : XFunction} {x : Nat} {l : loc}
    (h : (variableInfo fn x).fixed = some l) (hx : x < fn.variables.size) :
    fixedAt fn.variables x = some l := by
  unfold variableInfo at h; unfold fixedAt
  rw [Array.getElem?_eq_getElem hx] at h ⊢
  simpa using h

/-- A range variable is unfixed, in range, below the range count, and keyed by a register key. -/
theorem Ctx.range (C : Ctx cfg context f env t eb) {x key : Nat} (h : RangeOf t x key) :
    x < t.ranges.parents.size ∧ x < t.function.variables.size ∧
      fixedAt t.function.variables x = none ∧ 0 < key :=
  ⟨(C.lay.range_type x key h).1, (C.lay.range_type x key h).2.1, C.lay.range_unfixed x key h,
    C.lay.range_key x key h⟩

/-- An unfixed variable is not a machine register's variable. -/
theorem Ctx.not_machine (C : Ctx cfg context f env t eb) {x : Nat}
    (hx : x < t.function.variables.size) (hfix : fixedAt t.function.variables x = none) (m : mreg) :
    machineIndex m ≠ x := by
  intro he
  subst he
  have := fixed_of_variableInfo (trace_machineFixed C.ok m hx) hx
  rw [this] at hfix; cases hfix

/-- The parameter a live range variable's key names is the root of an entry pair. -/
theorem Ctx.param_pair (C : Ctx cfg context f env t eb) {x key : Nat}
    (hx : x ∈ t.liveness.before[eb.successor]?.getD {}) (hR : RangeOf t x key)
    {k : Nat} (hk : k < f.fn_params.length)
    (he : PArith.BinPos.Pos.of_nat key = f.fn_params[k]) :
    key = regKey f.fn_params[k] ∧ x = paramRoot t f.fn_params[k] ∧ ∃ s', (s', x) ∈ eb.pairs := by
  have hkey := of_nat_eq (C.range hR).2.2.2 he
  subst hkey
  have hroot := C.e4 x hx _ (List.getElem_mem hk) hR
  refine ⟨rfl, hroot, ?_⟩
  obtain ⟨s', hs'⟩ := eb.pairs_live k hk (hroot ▸ C.succ_after x hx)
  exact ⟨s', hroot ▸ hs'⟩

/-- The location of a parameter equation's pair source is the parameter's location. -/
theorem Ctx.pair_param (C : Ctx cfg context f env t eb) {s x : Nat} (hp : (s, x) ∈ eb.pairs)
    {k : Nat} (hk : k < f.fn_params.length) (hroot : x = paramRoot t f.fn_params[k]) :
    ∃ l, (Conventions.loc_parameters cfg f.fn_sig)[k]? = some (.One l) ∧ locOf t.coloring s = l := by
  obtain ⟨i, hi, l, hl, _, hls, hd, hkeys⟩ := C.pair hp
  have hik : regKey f.fn_params[k] = regKey f.fn_params[i] :=
    hkeys _ (hroot ▸ C.paramRoot_range (List.getElem_mem hk))
  have hreg : f.fn_params[k] = f.fn_params[i] := posToNat_injective hik
  have hki : k = i := (List.Nodup.getElem_inj (norepet_nodup C.wt.wt_norepet)).mp hreg
  subst hki
  exact ⟨l, hl, hls⟩

/-- Equations at a pair's destination have types its locations hold. -/
theorem Ctx.pair_types (C : Ctx cfg context f env t eb) {s x key : Nat} (hp : (s, x) ∈ eb.pairs)
    (hR : RangeOf t x key) :
    subtype (env (PArith.BinPos.Pos.of_nat key)) (Loc.type (locOf t.coloring x)) = true ∧
      subtype (env (PArith.BinPos.Pos.of_nat key)) (Loc.type (locOf t.coloring s)) = true := by
  obtain ⟨i, hi, l, hl, _, hls, hd, hkeys⟩ := C.pair hp
  have hkey := hkeys key hR
  subst hkey
  rw [of_nat_regKey]
  obtain ⟨ty, hty, hsub⟩ := param_loc_type cfg f.fn_sig C.win i l hl
  have henv : (proj_sig_args f.fn_sig)[i]? = some (env f.fn_params[i]) := by
    have h1 := congrArg (fun l => l[i]?) C.wt.wt_params
    rw [← h1]; erw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  rw [henv] at hty; cases hty
  refine ⟨?_, hls ▸ hsub⟩
  obtain ⟨_, hxs, hfix, _⟩ := C.range hR
  rcases C.lay.colour x hxs hfix with ⟨m, hm, _⟩ | ⟨ofs, ty, _, hm, hty⟩
  · rw [hm, type_reg]; exact subtype_any64 _
  · rw [hm]
    show subtype _ ty = true
    rcases hty with rfl | rfl
    · rw [(C.lay.range_type x _ hR).2.2 _ rfl]
      exact subtype_refl _
    · exact subtype_any64 _

end

/-! ## Colors, slots and live variables -/

theorem foldl_max_ge {α : Type} (g : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun count a => max count (g a)) init ∧
      ∀ a ∈ l, g a ≤ l.foldl (fun count a => max count (g a)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: l, init => by
      obtain ⟨h1, h2⟩ := foldl_max_ge g l (max init (g a))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 b hb

theorem allocatedStackWords_ge (c : Coloring) {x : Nat} {ofs : Z} {ty : typ}
    (h : c.locations[x]? = some (.S .Local ofs ty)) :
    (intOfZ ofs).toNat + slotWords ty ≤ allocatedStackWords c := by
  let g : loc → Nat := fun location => match location with
    | .S .Local offset type => (intOfZ offset).toNat + slotWords type
    | _ => 0
  have hfold : allocatedStackWords c = c.locations.toList.foldl (fun count a => max count (g a)) 0 := by
    unfold allocatedStackWords
    rw [← Array.foldl_toList]
    congr 1
    funext count location
    split <;> simp [g]
  rw [hfold]
  exact (foldl_max_ge g _ 0).2 _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? h))

theorem local_diff {ofs ofs' : Z} {ty ty' : typ} {slot : Nat} (hofs : 0 ≤ intOfZ ofs)
    (hb : (intOfZ ofs).toNat + slotWords ty ≤ slot) (h : (slot : Int) ≤ intOfZ ofs') :
    Loc.diff (.S .Local ofs ty) (.S .Local ofs' ty') := by
  right; left
  show ZArith.BinInt.Z.le (ZArith.BinInt.Z.add ofs (Locations.typesize ty)) ofs'
  simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.add, intOfZ_zOfInt]
  unfold slotWords at hb
  cases ty <;> simp [Locations.typesize] at hb ⊢ <;> omega

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {env : RTLtyping.regenv} {t : Trace} {eb : EntryBlock cfg f t}

/-- An unfixed variable's color avoids `FP0` and the local slots from `eb.slot` on. -/
theorem Ctx.colour_avoids (C : Ctx cfg context f env t eb) {x : Nat}
    (hx : x < t.function.variables.size) (hfix : fixedAt t.function.variables x = none) :
    Loc.diff (locOf t.coloring x) (.R FP0) ∧
      ∀ ofs ty, (eb.slot : Int) ≤ intOfZ ofs → Loc.diff (locOf t.coloring x) (.S .Local ofs ty) := by
  rcases C.lay.colour x hx hfix with ⟨m, hm, hne⟩ | ⟨ofs, ty, hofs, hm, -⟩
  · rw [hm]; exact ⟨hne, fun _ _ _ => trivial⟩
  · rw [hm]
    refine ⟨trivial, fun ofs' ty' h => local_diff hofs ?_ h⟩
    have hsz := C.coloring.1
    have hget : t.coloring.locations[x]? = some (.S .Local ofs ty) := by
      have : x < t.coloring.locations.size := hsz ▸ hx
      rw [Array.getElem?_eq_getElem this]
      unfold locOf at hm
      rw [Array.getElem?_eq_getElem this] at hm
      simpa using hm
    exact Nat.le_trans (allocatedStackWords_ge _ hget) eb.slot_above

/-- Variables live at the start of the entry block avoid the registers destroyed at entry. -/
theorem Ctx.entry_avoids (C : Ctx cfg context f env t eb) {x : Nat}
    (hx : x ∈ t.liveness.before[t.function.entry]?.getD {}) (hlt : x < t.function.variables.size)
    (hfix : fixedAt t.function.variables x = none) :
    ∀ m ∈ destroyed_at_function_entry, Loc.diff (.R m) (locOf t.coloring x) :=
  fun m hm => TraceConflicts.trace_entry C.ok m hm x hx (C.not_machine hlt hfix m)

/-- `x` is not written by `ins`. -/
def Keeps (x : Nat) : XInstruction → Prop
  | .move _ d | .reload _ d | .spill _ d => x ≠ d
  | .parmove _ ds _ _ => x ∉ ds
  | .branch _ => True
  | _ => False

theorem keeps_live (fn : XFunction) {x : Nat} :
    ∀ (code : List XInstruction) (A : IndexSet), (∀ ins ∈ code, Keeps x ins) → x ∈ A →
      x ∈ code.foldr (liveBefore fn) A
  | [], _, _, hx => hx
  | ins :: code, A, hk, hx => by
      have ih := keeps_live fn code A (fun i hi => hk i (by simp [hi])) hx
      have hins := hk ins (by simp)
      rw [List.foldr_cons]
      generalize code.foldr (liveBefore fn) A = B at ih
      cases ins with
      | move s d | reload s d | spill s d =>
          simp only [Keeps] at hins
          simp only [liveBefore]
          split
          · exact mem_insert'.2 (.inr (mem_erase'.2 ⟨hins, ih⟩))
          · exact ih
      | parmove ss ds _ _ =>
          exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨ih, hins⟩))
      | branch _ => exact ih
      | _ => exact hins.elim

/-- A variable live after the entry block that the entry moves do not write is live at its
start. -/
theorem Ctx.live_start (C : Ctx cfg context f env t eb) {x : Nat}
    (hx : x ∈ t.liveness.after[t.function.entry]?.getD {})
    (hk : ∀ ins ∈ eb.block.instructions, Keeps x ins) :
    x ∈ t.liveness.before[t.function.entry]?.getD {} :=
  (C.post _ eb.block eb.block_get).2 x (keeps_live _ _ _ hk hx)

end

theorem destroyed_by_move_sub (a b : loc) :
    ∀ m ∈ destroyed_by_move a b, m ∈ destroyed_at_function_entry := by
  intro m hm
  unfold destroyed_by_move at hm
  split at hm
  · next sl _ _ => cases sl <;> simp [LTL.destroyed_by_getstack, temp_for_parent_frame] at hm <;>
      simp [hm, destroyed_at_function_entry]
  · next _ _ ty _ => cases ty <;> simp [destroyed_by_setstack] at hm <;> simp [hm, destroyed_at_function_entry]
  · simp [destroyed_by_op] at hm

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {env : RTLtyping.regenv}

/-- A fixed variable has no origin. -/
theorem Ctx.noOrigin_fixed {A : Annotated cfg context f} {eb : EntryBlock cfg f A.trace}
    (C : Ctx cfg context f env A.trace eb) {s : Nat} {l : loc}
    (hs : fixedAt A.trace.function.variables s = some l) : NoOrigin A.origin s := by
  intro o ho
  rcases origin_sound A.origin_ok s o ho with h | ⟨k, _, hk⟩
  · exact h
  · rw [C.lay.range_unfixed s k hk] at hs; cases hs

/-- The entry equations of the non-spilled shapes: range variables at their colors. -/
theorem Ctx.eqs_plain {A : Annotated cfg context f} {eb : EntryBlock cfg f A.trace}
    (C : Ctx cfg context f env A.trace eb)
    (hmoves : eb.moves = entryCode eb.pairs eb.integerTemp eb.floatTemp) :
    ∀ q, EqSet.In q (A.before f.fn_entrypoint).eqs1 →
      ∃ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∃ key,
        x < A.trace.coloring.locations.size ∧
        q = AnnotationEdges.eqOf key (locOf A.trace.coloring x) ∧ RangeOf A.trace x key := by
  have hK : HoldsIn (eb.block.instructions.foldl (holdsStep A.origin) {}) fun _ _ => False := by
    rw [eb.block_code, hmoves]
    exact entryCode_holds _ _ _ _ fun p hp => by
      obtain ⟨_, _, _, _, hfix, _⟩ := C.pair (s := p.1) (d := p.2) hp
      exact C.noOrigin_fixed hfix
  intro q hq
  obtain ⟨x, hx, key, hlt, rfl, h⟩ :=
    entry_eq_class A eb (succ_holdsIn A.origin C.predWF eb (C.lay.entry_preds _ eb.block_get) hK) q hq
  exact ⟨x, hx, key, hlt, rfl, h.resolve_right id⟩

end

/-! ## Parameter locations as a list -/

theorem loc_parameters_shape (cfg : Config.CompilerConfig) (sg : signature)
    (hwin : X86_64.Archi.win64 cfg = false) :
    (Conventions.loc_parameters cfg sg).length = (proj_sig_args sg).length ∧
      ∀ k (hk : k < (Conventions.loc_parameters cfg sg).length), ∃ l,
        (Conventions.loc_parameters cfg sg)[k] = .One l := by
  have hl : X86.Conventions1.loc_arguments cfg sg =
      X86.Conventions1.loc_arguments_elf64 (proj_sig_args sg) .Z0 .Z0 .Z0 := by
    simp [X86.Conventions1.loc_arguments, hwin, X86_64.Archi.ptr64]
  obtain ⟨hone, hlen⟩ := allOne_elf64 (proj_sig_args sg) .Z0 .Z0 .Z0
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [Conventions.loc_parameters, List.length_map]
    show (X86.Conventions1.loc_arguments cfg sg).length = _
    rw [hl]; exact hlen
  · obtain ⟨l, he, _⟩ := EntryMoves.parameters_avoid_entry cfg sg hwin _ (List.getElem_mem hk)
    exact ⟨l, he⟩

theorem param_loc_avoids (cfg : Config.CompilerConfig) (sg : signature)
    (hwin : X86_64.Archi.win64 cfg = false) {k : Nat} {l : loc}
    (h : (Conventions.loc_parameters cfg sg)[k]? = some (.One l)) :
    ∀ m ∈ destroyed_at_function_entry, Loc.diff (.R m) l := by
  obtain ⟨l', he, hl'⟩ := EntryMoves.parameters_avoid_entry cfg sg hwin _ (List.mem_of_getElem? h)
  cases he
  exact fun m hm => Loc.diff_sym _ _ (hl' m hm)

theorem keeps_entryCode {pairs : List (Nat × Nat)} {it ft x : Nat} (e : RTL.node)
    (hx : ∀ s, (s, x) ∉ pairs) :
    ∀ ins ∈ entryCode pairs it ft ++ [XInstruction.branch e], Keeps x ins := by
  intro ins hins
  rcases List.mem_append.1 hins with h | h
  · unfold entryCode at h
    split at h
    · cases h
    · next s d =>
      simp only [List.mem_singleton] at h; subst h
      show x ≠ d
      rintro rfl; exact hx s (by simp)
    · simp only [List.mem_singleton] at h; subst h
      show x ∉ pairs.map Prod.snd
      intro hm
      obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
      exact hx p.1 (by rw [← he]; exact hp)
  · simp only [List.mem_singleton] at h; subst h; trivial

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {env : RTLtyping.regenv}

/-- The entry obligation for the non-spilled shapes, given moves tracked with a renaming that sends
each pair's destination color to its source's and keeps the other live range variables. -/
theorem Ctx.finish_plain {A : Annotated cfg context f} {eb : EntryBlock cfg f A.trace}
    (C : Ctx cfg context f env A.trace eb)
    (hmoves : eb.moves = entryCode eb.pairs eb.integerTemp eb.floatTemp)
    {mv' : List move} {M : eqs} {ρ : loc → loc}
    (hex : ∀ (accu : List move) (rest : List LTL.instruction),
      extract_moves_ext accu (eb.code ++ rest) = extract_moves_ext (mv'.reverse ++ accu) rest)
    (hM : track_moves env mv' (A.before f.fn_entrypoint) = some M)
    (hren : ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q (A.before f.fn_entrypoint).eqs1 ∧
      q'.ereg = q.ereg ∧ q'.ekind = q.ekind ∧ q'.eloc = ρ q.eloc)
    (hρd : ∀ s d, (s, d) ∈ eb.pairs → ρ (locOf A.trace.coloring d) = locOf A.trace.coloring s)
    (hρx : ∀ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∀ key, RangeOf A.trace x key →
      (∀ s, (s, x) ∉ eb.pairs) → ρ (locOf A.trace.coloring x) = locOf A.trace.coloring x) :
    ∀ mv, pair_entrypoints f A.trace.target = some mv → ∃ M, track_moves env mv (A.before f.fn_entrypoint) = some M ∧
      (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
        can_undef destroyed_at_function_entry M) = true := by
  obtain ⟨hlen, hone⟩ := loc_parameters_shape cfg f.fn_sig C.win
  have hlenp : f.fn_params.length = (Conventions.loc_parameters cfg f.fn_sig).length := by
    have h1 := congrArg List.length C.wt.wt_params
    erw [List.length_map] at h1
    rw [hlen, ← h1]
  refine entry_finish eb.target_code hex hM hren ?_ hlenp ?_ hone
  · intro q hq m hm
    obtain ⟨x, hx, key, _, rfl, hR⟩ := C.eqs_plain hmoves q hq
    by_cases hd : ∃ s, (s, x) ∈ eb.pairs
    · obtain ⟨s, hs⟩ := hd
      show Loc.diff _ (ρ (locOf A.trace.coloring x))
      rw [hρd s x hs]
      obtain ⟨i, _, l, hl, _, hls, _⟩ := C.pair hs
      rw [hls]; exact param_loc_avoids cfg f.fn_sig C.win hl m hm
    · have hnot : ∀ s, (s, x) ∉ eb.pairs := fun s h => hd ⟨s, h⟩
      show Loc.diff _ (ρ (locOf A.trace.coloring x))
      rw [hρx x hx key hR hnot]
      obtain ⟨_, hxs, hfix, _⟩ := C.range hR
      have hk : ∀ ins ∈ eb.block.instructions, Keeps x ins := by
        rw [eb.block_code, hmoves]; exact keeps_entryCode _ hnot
      exact C.entry_avoids (C.live_start (C.succ_after x hx) hk) hxs hfix m hm
  · intro q hq
    obtain ⟨x, hx, key, _, rfl, hR⟩ := C.eqs_plain hmoves q hq
    refine ⟨rfl, fun k hk he => ?_⟩
    obtain ⟨_, hroot, s', hs'⟩ := C.param_pair hx hR hk he
    obtain ⟨l, hl, hls⟩ := C.pair_param hs' hk hroot
    exact ⟨l, hl, (hρd s' x hs').trans hls⟩

end

/-! ## Emitted code of single moves -/

theorem locOf_of_alloc {c : Coloring} {x : Nat} {l : loc} (h : allocatedLocation c x = .ok l) :
    locOf c x = l ∧ x < c.locations.size := by
  have := Provenance.allocatedLocation_ok h
  exact ⟨by simp [locOf, this], (Array.getElem?_eq_some_iff.1 this).1⟩

theorem emit_single {c : Coloring} {s d n n' : Nat} {code : List LTL.instruction}
    {ins : XInstruction} (hins : ins = .move s d ∨ ins = .reload s d ∨ ins = .spill s d)
    (h : emitInstruction c ins n = .ok (code, n')) :
    emitMove (locOf c s) (locOf c d) = .ok code ∧ s < c.locations.size ∧ d < c.locations.size := by
  have key : ∀ (e : Except String (List LTL.instruction × Nat)),
      e = (do
        let a ← allocatedLocation c s
        let b ← allocatedLocation c d
        let m ← emitMove a b
        pure (m, n)) → e = .ok (code, n') →
      emitMove (locOf c s) (locOf c d) = .ok code ∧ s < c.locations.size ∧ d < c.locations.size := by
    intro e he h
    subst he
    cases hs : allocatedLocation c s with
    | error _ => simp [hs, bind, Except.bind] at h
    | ok a =>
    cases hd : allocatedLocation c d with
    | error _ => simp [hs, hd, bind, Except.bind] at h
    | ok b =>
    cases hm : emitMove a b with
    | error _ => simp [hs, hd, hm, bind, Except.bind] at h
    | ok m =>
    simp only [hs, hd, hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨h0, -⟩ := h
    subst h0
    obtain ⟨h1, h2⟩ := locOf_of_alloc hs
    obtain ⟨h3, h4⟩ := locOf_of_alloc hd
    exact ⟨by rw [h1, h3]; exact hm, h2, h4⟩
  rcases hins with rfl | rfl | rfl <;> exact key _ rfl h

theorem emitsAll_nil {c : Coloring} {n n' : Nat} {code : List LTL.instruction}
    (h : EmitsAll c [] n code n') : code = [] := by
  cases h; rfl

theorem emitsAll_one {c : Coloring} {ins : XInstruction} {n n' : Nat} {code : List LTL.instruction}
    (h : EmitsAll c [ins] n code n') : emitInstruction c ins n = .ok (code, n') := by
  cases h with
  | cons _ _ _ _ _ first others h1 h2 =>
      cases h2; simpa using h1

theorem emitsAll_two {c : Coloring} {i1 i2 : XInstruction} {n n' : Nat}
    {code : List LTL.instruction} (h : EmitsAll c [i1, i2] n code n') :
    ∃ c1 c2 m, emitInstruction c i1 n = .ok (c1, m) ∧ emitInstruction c i2 m = .ok (c2, n') ∧
      code = c1 ++ c2 := by
  cases h with
  | cons _ _ _ m _ first others h1 h2 =>
      exact ⟨first, others, m, h1, emitsAll_one h2, rfl⟩

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {env : RTLtyping.regenv}

/-- No entry moves. -/
theorem Ctx.case_nil {A : Annotated cfg context f} {eb : EntryBlock cfg f A.trace}
    (C : Ctx cfg context f env A.trace eb)
    (hmoves : eb.moves = entryCode eb.pairs eb.integerTemp eb.floatTemp) (hp : eb.pairs = []) :
    ∀ mv, pair_entrypoints f A.trace.target = some mv → ∃ M, track_moves env mv (A.before f.fn_entrypoint) = some M ∧
      (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
        can_undef destroyed_at_function_entry M) = true := by
  have hcode : eb.code = [] := by
    have he := eb.emitted
    rw [hmoves, hp] at he
    exact emitsAll_nil he
  refine C.finish_plain hmoves (mv' := []) (ρ := id) (fun accu rest => by rw [hcode]; rfl) rfl
    (fun q' h => ⟨q', h, rfl, rfl, rfl⟩) (fun s d h => by rw [hp] at h; cases h)
    (fun _ _ _ _ _ => rfl)

end

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {env : RTLtyping.regenv}

/-- A move's destination avoids what lives after it, except its source. -/
theorem Ctx.move_conflict {t : Trace} {eb : EntryBlock cfg f t} (C : Ctx cfg context f env t eb)
    {pre post : List XInstruction} {ins : XInstruction} {s d : Nat}
    (hins : ins = .move s d ∨ ins = .reload s d ∨ ins = .spill s d)
    (hsplit : eb.block.instructions = pre ++ ins :: post) {x : Nat}
    (hx : x ∈ post.foldr (liveBefore t.function) (t.liveness.after[t.function.entry]?.getD {}))
    (hxs : x ≠ s) (hxd : x ≠ d) : Loc.diff (locOf t.coloring x) (locOf t.coloring d) := by
  have h := TraceConflicts.trace_conflicts C.ok _ _ eb.block_get pre ins post hsplit
  have hmem : (d, (post.foldr (liveBefore t.function) (t.liveness.after[t.function.entry]?.getD {})).erase s) ∈
      InterferenceSound.requiredEdges cfg ins
        (post.foldr (liveBefore t.function) (t.liveness.after[t.function.entry]?.getD {})) := by
    rcases hins with rfl | rfl | rfl <;> simp [InterferenceSound.requiredEdges]
  exact Loc.diff_sym _ _ (h _ hmem x (mem_erase'.2 ⟨hxs, hx⟩) (Ne.symm hxd))

/-- A single entry move. -/
theorem Ctx.case_move {A : Annotated cfg context f} {eb : EntryBlock cfg f A.trace}
    (C : Ctx cfg context f env A.trace eb) (hPT : ParmoveTrack)
    (hmoves : eb.moves = entryCode eb.pairs eb.integerTemp eb.floatTemp) {s d : Nat}
    (hp : eb.pairs = [(s, d)]) :
    ∀ mv, pair_entrypoints f A.trace.target = some mv → ∃ M, track_moves env mv (A.before f.fn_entrypoint) = some M ∧
      (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
        can_undef destroyed_at_function_entry M) = true := by
  have hmv : eb.moves = [.move s d] := by rw [hmoves, hp]; rfl
  have hem := eb.emitted
  rw [hmv] at hem
  obtain ⟨hemit, _, _⟩ := emit_single (.inl rfl) (emitsAll_one hem)
  obtain ⟨mv', hex, htr⟩ := hPT.2 env _ _ _ hemit
  have hinstr : eb.block.instructions = [] ++ XInstruction.move s d :: [.branch f.fn_entrypoint] := by
    rw [eb.block_code, hmv]; rfl
  have hsd : (s, d) ∈ eb.pairs := by rw [hp]; simp
  obtain ⟨_, _, l, _, hfix, _, _⟩ := C.pair hsd
  -- the other live range variables avoid the destination and the move's destroyed registers
  have hother : ∀ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∀ key, RangeOf A.trace x key →
      x ≠ d → Loc.diff (locOf A.trace.coloring x) (locOf A.trace.coloring d) ∧
        ∀ m ∈ destroyed_at_function_entry, Loc.diff (locOf A.trace.coloring x) (.R m) := by
    intro x hx key hR hxd
    obtain ⟨_, hxs, hxfix, _⟩ := C.range hR
    have hxs' : x ≠ s := by rintro rfl; rw [hxfix] at hfix; cases hfix
    refine ⟨C.move_conflict (.inl rfl) hinstr (C.succ_after x hx) hxs' hxd, fun m hm => ?_⟩
    have hk : ∀ ins ∈ eb.block.instructions, Keeps x ins := by
      rw [hinstr]; intro ins hins
      simp only [List.nil_append, List.mem_cons, List.mem_singleton] at hins
      rcases hins with rfl | rfl | h
      · exact hxd
      · trivial
      · cases h
    exact Loc.diff_sym _ _ (C.entry_avoids (C.live_start (C.succ_after x hx) hk) hxs hxfix m hm)
  have hsafe : MoveSafe env (locOf A.trace.coloring s) (locOf A.trace.coloring d)
      (A.before f.fn_entrypoint) := by
    intro q hq
    obtain ⟨x, hx, key, _, rfl, hR⟩ := C.eqs_plain hmoves q hq
    by_cases hxd : x = d
    · subst hxd
      exact .inl ⟨rfl, C.pair_types hsd hR⟩
    · obtain ⟨h1, h2⟩ := hother x hx key hR hxd
      exact .inr ⟨h1, fun m hm => h2 m (destroyed_by_move_sub _ _ m hm)⟩
  obtain ⟨M, hM, hren⟩ := htr _ hsafe
  refine C.finish_plain hmoves (ρ := fun l => if l = locOf A.trace.coloring d then locOf A.trace.coloring s else l) hex hM hren ?_ ?_
  · intro s' d' h
    rw [hp] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · intro x hx key hR hnot
    have hxd : x ≠ d := by rintro rfl; exact hnot s hsd
    have := Loc.diff_not_eq _ _ (hother x hx key hR hxd).1
    simp [this]

end

/-! ## The parallel-move shape -/

theorem param_loc_shape (cfg : Config.CompilerConfig) (sg : signature)
    (hwin : X86_64.Archi.win64 cfg = false) {i : Nat} {l : loc}
    (h : (Conventions.loc_parameters cfg sg)[i]? = some (.One l)) :
    (∃ m, l = .R m) ∨ ∃ o ty, l = .S .Incoming o ty := by
  simp only [Conventions.loc_parameters, List.getElem?_map] at h
  cases ha : (X86.Conventions1.loc_arguments cfg sg)[i]? with
  | none => erw [ha] at h; cases h
  | some p =>
      erw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      cases p with
      | Twolong _ _ => cases h
      | One a =>
          simp only [map_rpair, rpair.One.injEq] at h
          have ha' : (X86.Conventions1.loc_arguments_elf64 (proj_sig_args sg) .Z0 .Z0 .Z0)[i]? =
              some (.One a) := by
            simpa [X86.Conventions1.loc_arguments, hwin, X86_64.Archi.ptr64] using ha
          obtain ⟨ty, _, hl⟩ := elf64_types _ _ _ _ i a ha'
          rcases hl with ⟨m, rfl⟩ | ⟨o, rfl⟩
          · exact .inl ⟨m, h.symm⟩
          · exact .inr ⟨o, ty, h.symm⟩

theorem mapM_alloc {c : Coloring} :
    ∀ (xs : List Nat) (ls : List loc), xs.mapM (allocatedLocation c) = .ok ls →
      ls = xs.map (locOf c) ∧ ∀ x ∈ xs, x < c.locations.size
  | [], ls, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | x :: xs, ls, h => by
      rw [List.mapM_cons] at h
      cases hx : allocatedLocation c x with
      | error _ => simp [hx, bind, Except.bind] at h
      | ok l =>
      cases hxs : xs.mapM (allocatedLocation c) with
      | error _ => simp [hx, hxs, bind, Except.bind] at h
      | ok ls' =>
      simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := locOf_of_alloc hx
      obtain ⟨h3, h4⟩ := mapM_alloc xs ls' hxs
      refine ⟨by rw [← h1, h3]; rfl, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h2
      · exact h4 y hy

theorem alloc_reg {c : Coloring} {x : Nat} {m : mreg} (h : allocatedRegister c x = .ok m) :
    locOf c x = .R m ∧ x < c.locations.size := by
  unfold allocatedRegister at h
  cases hx : allocatedLocation c x with
  | error _ => simp [hx, bind, Except.bind] at h
  | ok l =>
      simp only [hx, bind, Except.bind] at h
      obtain ⟨h1, h2⟩ := locOf_of_alloc hx
      cases l with
      | R r => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨h1, h2⟩
      | S _ _ _ => simp [throw, throwThe, MonadExceptOf.throw] at h

theorem emit_parmove {c : Coloring} {ss ds : List Nat} {it ft n n' : Nat}
    {code : List LTL.instruction} (h : emitInstruction c (.parmove ss ds it ft) n = .ok (code, n')) :
    ∃ IT FT, locOf c it = .R IT ∧ locOf c ft = .R FT ∧ it < c.locations.size ∧
      ft < c.locations.size ∧ resolveParallelMoves (ss.map (locOf c)) (ds.map (locOf c)) IT FT n = .ok (code, n') := by
  simp only [emitInstruction] at h
  cases hs : ss.mapM (allocatedLocation c) with
  | error _ => simp [hs, bind, Except.bind] at h
  | ok ls =>
  cases hd : ds.mapM (allocatedLocation c) with
  | error _ => simp [hs, hd, bind, Except.bind] at h
  | ok ld =>
  cases hi : allocatedRegister c it with
  | error _ => simp [hs, hd, hi, bind, Except.bind] at h
  | ok IT =>
  cases hf : allocatedRegister c ft with
  | error _ => simp [hs, hd, hi, hf, bind, Except.bind] at h
  | ok FT =>
  simp only [hs, hd, hi, hf, bind, Except.bind] at h
  refine ⟨IT, FT, (alloc_reg hi).1, (alloc_reg hf).1, (alloc_reg hi).2, (alloc_reg hf).2, ?_⟩
  rw [← (mapM_alloc ss ls hs).1, ← (mapM_alloc ds ld hd).1]
  exact h

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
  {env : RTLtyping.regenv}

theorem entryCode_parmove {pairs : List (Nat × Nat)} {it ft : Nat} (h0 : pairs ≠ [])
    (h1 : ∀ p, pairs ≠ [p]) :
    entryCode pairs it ft = [.parmove (pairs.map Prod.fst) (pairs.map Prod.snd) it ft] := by
  unfold entryCode
  split
  · exact absurd rfl h0
  · next s d => exact absurd rfl (h1 (s, d))
  · rfl

/-- The entry parallel move. -/
theorem Ctx.case_parmove {A : Annotated cfg context f} {eb : EntryBlock cfg f A.trace}
    (C : Ctx cfg context f env A.trace eb) (hPT : ParmoveTrack)
    (hmoves : eb.moves = entryCode eb.pairs eb.integerTemp eb.floatTemp)
    (h0 : eb.pairs ≠ []) (h1 : ∀ p, eb.pairs ≠ [p]) :
    ∀ mv, pair_entrypoints f A.trace.target = some mv → ∃ M, track_moves env mv (A.before f.fn_entrypoint) = some M ∧
      (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
        can_undef destroyed_at_function_entry M) = true := by
  have hmv : eb.moves = [.parmove (eb.pairs.map Prod.fst) (eb.pairs.map Prod.snd) eb.integerTemp eb.floatTemp] := by
    rw [hmoves, entryCode_parmove h0 h1]
  have hem := eb.emitted
  rw [hmv] at hem
  obtain ⟨IT, FT, hIT, hFT, hITlt, hFTlt, hres⟩ := emit_parmove (emitsAll_one hem)
  have hlen : ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring)).length = ((eb.pairs.map Prod.snd).map (locOf A.trace.coloring)).length := by simp
  have hinstr : eb.block.instructions =
      [] ++ XInstruction.parmove (eb.pairs.map Prod.fst) (eb.pairs.map Prod.snd) eb.integerTemp eb.floatTemp :: [.branch f.fn_entrypoint] := by
    rw [eb.block_code, hmv]; rfl
  have hpost : [XInstruction.branch f.fn_entrypoint].foldr (liveBefore A.trace.function) (A.trace.liveness.after[A.trace.function.entry]?.getD {}) = (A.trace.liveness.after[A.trace.function.entry]?.getD {}) := rfl
  have hconf := TraceConflicts.trace_conflicts C.ok _ _ eb.block_get [] _ _ hinstr
  have hextra := EntryConflicts.trace_extra C.ok _ _ eb.block_get [] _ _ hinstr
  rw [hpost] at hconf hextra
  obtain ⟨hsz, _, hfc, _⟩ := C.coloring
  obtain ⟨hitf, hftf, hitu, hftu⟩ := eb.temps_fresh
  -- facts about each pair
  have hpairs : ∀ p ∈ eb.pairs, ∃ i, ∃ (_ : i < f.fn_params.length), ∃ l,
      (Conventions.loc_parameters cfg f.fn_sig)[i]? = some (.One l) ∧ locOf A.trace.coloring p.1 = l ∧
      RangeOf A.trace p.2 (regKey f.fn_params[i]) ∧ fixedAt A.trace.function.variables p.1 = some l := by
    intro p hp
    obtain ⟨i, hi, l, hl, hfix, hls, hd, _⟩ := C.pair (s := p.1) (d := p.2) hp
    exact ⟨i, hi, l, hl, hls, hd ▸ C.paramRoot_range (List.getElem_mem hi), hfix⟩
  have hdst : ∀ d ∈ (eb.pairs.map Prod.snd), ∃ k, RangeOf A.trace d k := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    obtain ⟨i, _, _, _, _, hR, _⟩ := hpairs p hp
    exact ⟨_, hR⟩
  have hsrc : ∀ l ∈ ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring)), ∃ (i : Nat) (l' : loc), (Conventions.loc_parameters cfg f.fn_sig)[i]? = some (.One l') ∧ l = l' := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, _, l', hl', hls, _⟩ := hpairs p hp
    exact ⟨i, l', hl', hls⟩
  -- destinations are pairwise disjoint
  have hpw : ((eb.pairs.map Prod.snd).map (locOf A.trace.coloring)).Pairwise Loc.diff := by
    have hnd : (eb.pairs.map Prod.snd).Nodup := C.lay.pairs_nodup eb
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hnd
    exact hextra (a, setOfList (eb.pairs.map Prod.snd))
      (by simp only [EntryConflicts.extraEdges]; exact List.mem_append_left _ (List.mem_map_of_mem ha)) b
      ((mem_setOfList _ _).2 hb) hab
  -- names for the pieces
  have hdfacts : ∀ d ∈ (eb.pairs.map Prod.snd), d < A.trace.function.variables.size ∧
      fixedAt A.trace.function.variables d = none ∧ d < A.trace.ranges.parents.size := by
    intro d hd
    obtain ⟨k, hk⟩ := hdst d hd
    obtain ⟨h1, h2, h3, _⟩ := C.range hk
    exact ⟨h2, h3, h1⟩
  have hsrcAvoid : ∀ l ∈ ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring)),
      ∀ m ∈ destroyed_at_function_entry, Loc.diff (.R m) l := by
    intro l hl m hm
    obtain ⟨i, l', hl', rfl⟩ := hsrc l hl
    exact param_loc_avoids cfg f.fn_sig C.win hl' m hm
  have hfp : (∀ l ∈ ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring)) ++
      ((eb.pairs.map Prod.snd).map (locOf A.trace.coloring)), Loc.diff l (.R FP0)) ∧ FT ≠ FP0 := by
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_append.1 hl with hl | hl
      · exact Loc.diff_sym _ _ (hsrcAvoid l hl FP0 (by simp [destroyed_at_function_entry]))
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
        obtain ⟨h1, h2, _⟩ := hdfacts d hd
        exact (C.colour_avoids h1 h2).1
    · have h := (C.colour_avoids (hsz ▸ hFTlt) hftu).1
      rw [hFT] at h
      exact h
  have hslotP : ∀ l ∈ ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring)) ++
      ((eb.pairs.map Prod.snd).map (locOf A.trace.coloring)), ∀ ofs ty, (eb.slot : Int) ≤ intOfZ ofs →
      Loc.diff l (.S .Local ofs ty) := by
    intro l hl ofs ty hle
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨i, l', hl', rfl⟩ := hsrc l hl
      rcases param_loc_shape cfg f.fn_sig C.win hl' with ⟨m, rfl⟩ | ⟨o, ty', rfl⟩
      · trivial
      · left; intro h; cases h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
      obtain ⟨h1, h2, _⟩ := hdfacts d hd
      exact (C.colour_avoids h1 h2).2 ofs ty hle
  have hax : (∃ ofs ty, loc.S .Incoming ofs ty ∈ ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring))) →
      (∀ s ∈ ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring)), Loc.diff s (.R AX) ∧
        ((∃ m, s = .R m) ∨ ∃ ofs ty, s = .S .Incoming ofs ty)) ∧
      (∀ d ∈ ((eb.pairs.map Prod.snd).map (locOf A.trace.coloring)), Loc.diff d (.R AX) ∧
        ((∃ m, d = .R m) ∨ ∃ ofs ty, d = .S .Local ofs ty)) := by
    intro ⟨ofs0, ty0, hin⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · refine ⟨Loc.diff_sym _ _ (hsrcAvoid l hl AX (by simp [destroyed_at_function_entry])), ?_⟩
      obtain ⟨i, l', hl', rfl⟩ := hsrc l hl
      exact param_loc_shape cfg f.fn_sig C.win hl'
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
      obtain ⟨h1, h2, _⟩ := hdfacts d hd
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx, hxl⟩ := List.mem_map.1 hin
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨_, _, l', _, hls, _, hfix⟩ := hpairs p hp
        have hinc : incoming A.trace.function p.1 = true := by
          rw [hxl] at hls; subst hls
          unfold incoming variableInfo
          unfold fixedAt at hfix
          cases hv : A.trace.function.variables[p.1]? with
          | none => rw [hv] at hfix; cases hfix
          | some v => rw [hv] at hfix; simp only [Option.bind_some] at hfix; simp [hfix]
        have hany : (eb.pairs.map Prod.fst).any (incoming A.trace.function) = true :=
          List.any_eq_true.2 ⟨p.1, hx, hinc⟩
        have hmem := hextra (machineIndex temp_for_parent_frame,
            addUses (eb.pairs.map Prod.snd) (setRemove (eb.pairs.map Prod.snd)
              (A.trace.liveness.after[A.trace.function.entry]?.getD {})))
          (by simp only [EntryConflicts.extraEdges, hany, if_true]; simp) d
          ((mem_addUses _ _ _).2 (.inr hd)) (C.not_machine h1 h2 _)
        have hmi := ((trace_fixedV C.ok).2 temp_for_parent_frame).1
        rw [hfc _ (hsz ▸ hmi)] at hmem
        exact Loc.diff_sym _ _ hmem
      · rcases C.lay.colour d h1 h2 with ⟨m, hm, _⟩ | ⟨ofs, ty, _, hm, -⟩
        · exact .inl ⟨m, hm⟩
        · exact .inr ⟨ofs, ty, hm⟩
  -- the other live range variables
  have hnotds : ∀ x, (∀ s, (s, x) ∉ eb.pairs) → x ∉ eb.pairs.map Prod.snd := by
    intro x hnot hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hnot p.1 hp
  have hother : ∀ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∀ key, RangeOf A.trace x key →
      (∀ s, (s, x) ∉ eb.pairs) →
      ∀ y ∈ eb.integerTemp :: eb.floatTemp :: eb.pairs.map Prod.snd, Loc.diff (locOf A.trace.coloring y) (locOf A.trace.coloring x) := by
    intro x hx key hR hnot y hy
    obtain ⟨hxp, _, _, _⟩ := C.range hR
    refine hconf (y, setRemove (eb.pairs.map Prod.snd) (A.trace.liveness.after[A.trace.function.entry]?.getD {}))
      (by simp only [InterferenceSound.requiredEdges]; exact List.mem_map_of_mem hy) x
      ((mem_setRemove _ _ _).2 ⟨C.succ_after x hx, hnotds x hnot⟩) ?_
    rintro rfl
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · exact hnotds _ hnot hy
  have hdiffd : ∀ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∀ key, RangeOf A.trace x key →
      (∀ s, (s, x) ∉ eb.pairs) →
      ∀ d ∈ ((eb.pairs.map Prod.snd).map (locOf A.trace.coloring)), Loc.diff (locOf A.trace.coloring x) d := by
    intro x hx key hR hnot d hd
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
    exact Loc.diff_sym _ _ (hother x hx key hR hnot y (by simp [hy]))
  have hsafe : ParSafe env ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring))
      ((eb.pairs.map Prod.snd).map (locOf A.trace.coloring)) IT FT eb.slot (A.before f.fn_entrypoint) := by
    intro q hq
    obtain ⟨x, hx, key, _, rfl, hR⟩ := C.eqs_plain hmoves q hq
    by_cases hd : ∃ s, (s, x) ∈ eb.pairs
    · obtain ⟨s, hs⟩ := hd
      obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 hs
      refine .inl ⟨i, by simpa using hi, by simpa using hi, ?_, ?_, ?_⟩
      · show locOf A.trace.coloring x = _
        simp [hpi]
      · simp only [List.getElem_map, hpi]; exact (C.pair_types hs hR).1
      · simp only [List.getElem_map, hpi]; exact (C.pair_types hs hR).2
    · have hnot : ∀ s, (s, x) ∉ eb.pairs := fun s h => hd ⟨s, h⟩
      obtain ⟨_, hxs, hxfix, _⟩ := C.range hR
      have hk : ∀ ins ∈ eb.block.instructions, Keeps x ins := by
        rw [eb.block_code, hmoves]; exact keeps_entryCode _ hnot
      have hent := C.entry_avoids (C.live_start (C.succ_after x hx) hk) hxs hxfix
      have hIT' := hother x hx key hR hnot eb.integerTemp (by simp)
      have hFT' := hother x hx key hR hnot eb.floatTemp (by simp)
      rw [hIT] at hIT'; rw [hFT] at hFT'
      refine .inr ⟨hdiffd x hx key hR hnot, Loc.diff_sym _ _ hIT', Loc.diff_sym _ _ hFT',
        Loc.diff_sym _ _ (hent AX (by simp [destroyed_at_function_entry])),
        Loc.diff_sym _ _ (hent FP0 (by simp [destroyed_at_function_entry])),
        (C.colour_avoids hxs hxfix).2⟩
  obtain ⟨mv', hex, htr⟩ := hPT.1 env _ _ IT FT eb.slot eb.code eb.slot' hpw hfp hslotP hax hres
  obtain ⟨M, hM, hren⟩ := htr _ hsafe
  refine C.finish_plain hmoves hex hM hren ?_ ?_
  · intro s d hs
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 hs
    have h := parPre_dst (srcs := ((eb.pairs.map Prod.fst).map (locOf A.trace.coloring))) hlen hpw i
      (by simpa using hi)
    simpa [hpi] using h
  · intro x hx key hR hnot
    exact parPre_of_diff (hdiffd x hx key hR hnot)


/-! ## The reload/spill shape -/

theorem track_moves_append (env : RTLtyping.regenv) (a b : List move) (e : eqs) :
    track_moves env (a ++ b) e = (track_moves env b e).bind (track_moves env a) := by
  induction a with
  | nil => rw [List.nil_append]; cases track_moves env b e <;> rfl
  | cons x a ih =>
      cases hb : track_moves env b e with
      | none => cases x <;> simp [List.cons_append, track_moves, ih, hb]
      | some e' => cases x <;> simp [List.cons_append, track_moves, ih, hb]

theorem destroyed_by_move_reg (r : mreg) (l : loc) : ∀ m ∈ destroyed_by_move (.R r) l, m = FP0 := by
  intro m hm
  cases l with
  | R _ => simp [destroyed_by_move, destroyed_by_op] at hm
  | S _ _ ty => cases ty <;> simp [destroyed_by_move, destroyed_by_setstack] at hm <;> exact hm

theorem diff_reg_of_ne {r : mreg} {l : loc} (h : (loc.R r : loc) ≠ l) : Loc.diff (.R r) l := by
  cases l with
  | R r' => exact fun he => h (he ▸ rfl)
  | S _ _ _ => trivial

/-- The entry block that reloads a stack parameter into a register temporary and spills it to its
stack-allocated range. -/
theorem Ctx.case_spill {A : Annotated cfg context f} {eb : EntryBlock cfg f A.trace}
    (C : Ctx cfg context f env A.trace eb) (hPT : ParmoveTrack) {s d tmp : Nat}
    (hp : eb.pairs = [(s, d)]) (hmv : eb.moves = [.reload s tmp, .spill tmp d])
    (htmp : A.trace.ranges.parents.size ≤ tmp) :
    ∀ mv, pair_entrypoints f A.trace.target = some mv → ∃ M, track_moves env mv (A.before f.fn_entrypoint) = some M ∧
      (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
        can_undef destroyed_at_function_entry M) = true := by
  have hem := eb.emitted
  rw [hmv] at hem
  obtain ⟨c1, c2, _, he1, he2, hcode⟩ := emitsAll_two hem
  obtain ⟨hemit1, _, _⟩ := emit_single (.inr (.inl rfl)) he1
  obtain ⟨hemit2, _, _⟩ := emit_single (.inr (.inr rfl)) he2
  obtain ⟨mv1, hex1, htr1⟩ := hPT.2 env _ _ _ hemit1
  obtain ⟨mv2, hex2, htr2⟩ := hPT.2 env _ _ _ hemit2
  have hinstr : eb.block.instructions = [.reload s tmp, .spill tmp d, .branch f.fn_entrypoint] := by
    rw [eb.block_code, hmv]; rfl
  have hsd : (s, d) ∈ eb.pairs := by rw [hp]; simp
  obtain ⟨i, hi, l, hl, hfix, hls, hdroot, hkeys⟩ := C.pair hsd
  obtain ⟨⟨mt, hmt⟩, htfix, htlt⟩ := C.lay.reload_reg _ s tmp _ eb.block_get hinstr
  have htFP := (C.colour_avoids htlt htfix).1
  have hRd : RangeOf A.trace d (regKey f.fn_params[i]) := hdroot ▸ C.paramRoot_range (List.getElem_mem hi)
  have hnt : NoOrigin A.origin tmp := by
    intro o ho
    rcases origin_sound A.origin_ok tmp o ho with h | ⟨k, _, hk⟩
    · exact h
    · have := (C.range hk).1; omega
  have hK := reloadSpill_holds (origin := A.origin) s tmp d f.fn_entrypoint (C.noOrigin_fixed hfix) hnt
  rw [← hinstr] at hK
  have hcls := entry_eq_class A eb (succ_holdsIn A.origin C.predWF eb (C.lay.entry_preds _ eb.block_get) hK)
  -- the two classes of entry equations
  have hclass : ∀ q, EqSet.In q (A.before f.fn_entrypoint).eqs1 → ∃ x key,
      q = AnnotationEdges.eqOf key (locOf A.trace.coloring x) ∧
      (((x = d ∨ x = tmp) ∧ RangeOf A.trace d key) ∨
        (x ∈ A.trace.liveness.before[eb.successor]?.getD {} ∧ RangeOf A.trace x key ∧ x ≠ d)) := by
    intro q hq
    obtain ⟨x, hx, key, _, rfl, hR | ⟨rfl, o, ho, hko⟩⟩ := hcls q hq
    · by_cases hxd : x = d
      · subst hxd; exact ⟨x, key, rfl, .inl ⟨.inl rfl, hR⟩⟩
      · exact ⟨x, key, rfl, .inr ⟨hx, hR, hxd⟩⟩
    · rcases origin_sound A.origin_ok d o ho with rfl | ⟨k, rfl, hk⟩
      · cases hko
      · rw [List.mem_singleton] at hko; subst hko
        exact ⟨x, key, rfl, .inl ⟨.inr rfl, hk⟩⟩
  -- the other live range variables
  have hother : ∀ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∀ key, RangeOf A.trace x key → x ≠ d →
      Loc.diff (locOf A.trace.coloring x) (locOf A.trace.coloring d) ∧
      Loc.diff (locOf A.trace.coloring x) (locOf A.trace.coloring tmp) ∧
      ∀ m ∈ destroyed_at_function_entry, Loc.diff (locOf A.trace.coloring x) (.R m) := by
    intro x hx key hR hxd
    obtain ⟨hxp, hxs, hxfix, _⟩ := C.range hR
    have hxt : x ≠ tmp := by omega
    have hxs' : x ≠ s := by rintro rfl; rw [hxfix] at hfix; cases hfix
    refine ⟨C.move_conflict (pre := [.reload s tmp]) (.inr (.inr rfl)) hinstr (C.succ_after x hx) hxt hxd,
      C.move_conflict (pre := []) (.inr (.inl rfl)) hinstr ?_ hxs' hxt, fun m hm => ?_⟩
    · refine keeps_live _ _ _ (fun ins hins => ?_) (C.succ_after x hx)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl
      · exact hxd
      · trivial
    · have hk : ∀ ins ∈ eb.block.instructions, Keeps x ins := by
        rw [hinstr]; intro ins hins
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl
        · exact hxt
        · exact hxd
        · trivial
      exact Loc.diff_sym _ _ (C.entry_avoids (C.live_start (C.succ_after x hx) hk) hxs hxfix m hm)
  have hsub_t : ∀ ty, subtype ty (Loc.type (locOf A.trace.coloring tmp)) = true := by
    intro ty; rw [hmt, type_reg]; exact subtype_any64 ty
  -- the spill stage
  have hsafe2 : MoveSafe env (locOf A.trace.coloring tmp) (locOf A.trace.coloring d) (A.before f.fn_entrypoint) := by
    intro q hq
    obtain ⟨x, key, rfl, ⟨hxdt, hR⟩ | ⟨hx, hR, hxd⟩⟩ := hclass q hq
    · by_cases he : locOf A.trace.coloring x = locOf A.trace.coloring d
      · exact .inl ⟨he, (C.pair_types hsd hR).1, hsub_t _⟩
      · have hxt : x = tmp := hxdt.resolve_left (fun h => he (h ▸ rfl))
        subst x
        refine .inr ⟨?_, fun m hm => ?_⟩
        · show Loc.diff (locOf A.trace.coloring tmp) _
          rw [hmt] at he ⊢; exact diff_reg_of_ne he
        · show Loc.diff (locOf A.trace.coloring tmp) _
          rw [hmt] at hm
          rw [destroyed_by_move_reg _ _ m hm]; exact htFP
    · obtain ⟨h1, _, h3⟩ := hother x hx key hR hxd
      exact .inr ⟨h1, fun m hm => h3 m (destroyed_by_move_sub _ _ m hm)⟩
  obtain ⟨M1, hM1, hren1⟩ := htr2 _ hsafe2
  -- the reload stage
  have hsafe1 : MoveSafe env (locOf A.trace.coloring s) (locOf A.trace.coloring tmp) M1 := by
    intro q' hq'
    obtain ⟨q, hq, hreg, hkind, hloc⟩ := hren1 q' hq'
    obtain ⟨x, key, rfl, ⟨hxdt, hR⟩ | ⟨hx, hR, hxd⟩⟩ := hclass q hq
    · have hl' : q'.eloc = locOf A.trace.coloring tmp := by
        rw [hloc]
        rcases hxdt with rfl | rfl
        · exact if_pos rfl
        · split <;> rfl
      rw [hreg, hkind, hl']
      exact .inl ⟨rfl, hsub_t _, (C.pair_types hsd hR).2⟩
    · obtain ⟨h1, h2, h3⟩ := hother x hx key hR hxd
      have hl' : q'.eloc = locOf A.trace.coloring x := by
        rw [hloc]; exact if_neg (Loc.diff_not_eq _ _ h1)
      rw [hreg, hkind, hl']
      exact .inr ⟨h2, fun m hm => h3 m (destroyed_by_move_sub _ _ m hm)⟩
  obtain ⟨M2, hM2, hren2⟩ := htr1 _ hsafe1
  -- finish
  let ρ : loc → loc := fun l =>
    if (if l = locOf A.trace.coloring d then locOf A.trace.coloring tmp else l) = locOf A.trace.coloring tmp
    then locOf A.trace.coloring s else (if l = locOf A.trace.coloring d then locOf A.trace.coloring tmp else l)
  have hρA : ∀ x, (x = d ∨ x = tmp) → ρ (locOf A.trace.coloring x) = locOf A.trace.coloring s := by
    intro x hx
    rcases hx with rfl | rfl
    · simp [ρ]
    · by_cases h : locOf A.trace.coloring x = locOf A.trace.coloring d <;> simp [ρ, h]
  have hρB : ∀ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∀ key, RangeOf A.trace x key → x ≠ d →
      ρ (locOf A.trace.coloring x) = locOf A.trace.coloring x := by
    intro x hx key hR hxd
    obtain ⟨h1, h2, _⟩ := hother x hx key hR hxd
    simp [ρ, Loc.diff_not_eq _ _ h1, Loc.diff_not_eq _ _ h2]
  obtain ⟨hlen, hone⟩ := loc_parameters_shape cfg f.fn_sig C.win
  have hlenp : f.fn_params.length = (Conventions.loc_parameters cfg f.fn_sig).length := by
    have h1 := congrArg List.length C.wt.wt_params
    erw [List.length_map] at h1
    rw [hlen, ← h1]
  refine entry_finish (mv' := mv1 ++ mv2) (M := M2) (ρ := ρ) eb.target_code ?_ ?_ ?_ ?_ hlenp ?_ hone
  · intro accu rest
    rw [hcode, List.append_assoc, hex1, hex2, List.reverse_append, List.append_assoc]
  · rw [track_moves_append, hM1]; exact hM2
  · intro q'' hq''
    obtain ⟨q', hq', hreg', hkind', hloc'⟩ := hren2 q'' hq''
    obtain ⟨q, hq, hreg, hkind, hloc⟩ := hren1 q' hq'
    exact ⟨q, hq, hreg'.trans hreg, hkind'.trans hkind, by rw [hloc', hloc]⟩
  · intro q hq m hm
    obtain ⟨x, key, rfl, ⟨hxdt, _⟩ | ⟨hx, hR, hxd⟩⟩ := hclass q hq
    · show Loc.diff _ (ρ (locOf A.trace.coloring x))
      rw [hρA x hxdt, hls]; exact param_loc_avoids cfg f.fn_sig C.win hl m hm
    · show Loc.diff _ (ρ (locOf A.trace.coloring x))
      rw [hρB x hx key hR hxd]
      exact Loc.diff_sym _ _ ((hother x hx key hR hxd).2.2 m hm)
  · intro q hq
    obtain ⟨x, key, rfl, ⟨hxdt, hR⟩ | ⟨hx, hR, hxd⟩⟩ := hclass q hq
    · refine ⟨rfl, fun k hk he => ?_⟩
      have hkey := hkeys key hR
      subst hkey
      have hreg : f.fn_params[i] = f.fn_params[k] := by
        have : PArith.BinPos.Pos.of_nat (regKey f.fn_params[i]) = f.fn_params[k] := he
        rwa [of_nat_regKey] at this
      have hki : i = k := (List.Nodup.getElem_inj (norepet_nodup C.wt.wt_norepet)).mp hreg
      subst hki
      exact ⟨l, hl, (hρA x hxdt).trans hls⟩
    · refine ⟨rfl, fun k hk he => ?_⟩
      obtain ⟨_, _, s', hs'⟩ := C.param_pair hx hR hk he
      rw [hp] at hs'
      simp only [List.mem_singleton, Prod.mk.injEq] at hs'
      exact absurd hs'.2 hxd

end


/-! ## The entry obligation -/

/-- **`BudgetObligation.entry`** from E1, E4, E7 and `SlotBlocks` (`ParmoveTrack` is
`ParMoves.parmoveTrack`). -/
theorem entry_obligation {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {env : RTLtyping.regenv} (hwin : X86_64.Archi.win64 cfg = false)
    (hwt : RTLtyping.wt_function cfg f env) (hE1 : EntryBlockFacts cfg context f)
    (hE4 : EntryLiveRootsFacts cfg context f) (hE7 : EntryLayoutFacts cfg context f env)
    (hSB : ∀ t, allocateTrace cfg context f = .ok t → SlotSeparation.SlotBlocks t.function) :
    ∀ (A : Annotated cfg context f) mv, pair_entrypoints f A.trace.target = some mv →
      ∃ M, track_moves env mv (A.before f.fn_entrypoint) = some M ∧
        (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
          can_undef destroyed_at_function_entry M) = true := by
  intro A
  obtain ⟨eb⟩ := hE1 A.trace A.trace_ok
  have C : Ctx cfg context f env A.trace eb :=
    { ok := A.trace_ok, lay := hE7 A.trace A.trace_ok,
      e4 := hE4 A.trace A.trace_ok eb.successor eb.successorBlock eb.successor_get eb.successor_source,
      win := hwin, wt := hwt,
      slot := SlotSeparation.trace_slotEdgesSeparated_of A.trace_ok (hSB A.trace A.trace_ok) }
  have hPT := ParMoves.parmoveTrack
  rcases eb.moves_shape with hmoves | ⟨s, d, tmp, hp, hmv, htmp, _, _⟩
  · match hp : eb.pairs with
    | [] => exact C.case_nil hmoves hp
    | [(s, d)] => exact C.case_move hPT hmoves hp
    | p1 :: p2 :: ps =>
        exact C.case_parmove hPT hmoves (by rw [hp]; simp) (fun p => by rw [hp]; simp)
  · exact C.case_spill hPT hp hmv htmp

end CompCert4Lean.Allocator.Complete.EntryShapes
