import CompCert4Lean.Allocator.Complete.BridgeLTL

/-!
# Allocated builtins pass the bridge's check

The allocator turns an RTL builtin `Ibuiltin ef rargs rres` into an LTL builtin
`Lbuiltin ef args res` of the same shape. Each register leaf `r` becomes a
location of the right class: a machine register of `r`'s register class, or,
for annotations only, a local stack slot. Fixed-register constraints
(`builtinConstraints`) hold of the result.

`RTLBuiltinReady` checks the RTL side: the builtin kind, its operand shapes
and the classes of its registers. `builtinOK_of_match` shows that an LTL
builtin matching a ready RTL builtin in this way passes the bridge's check
(`BridgeLTL.builtinOK`).

The emission facts (`argsMatch`, `resMatch`, `ConstraintsHold`) are the
interface expected from the allocator's emission proofs.
-/

namespace CompCert4Lean.Allocator.Complete.BridgeAllocation

open CompCert4Lean.Common.AST
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Asm
open CompCert4Lean.Allocator.Complete.BridgeCompat
open CompCert4Lean.Allocator.Complete.BridgeLinear
open CompCert4Lean.Allocator.Complete.BridgeLTL

abbrev Reg := CompCert4Lean.Backend.Registers.reg
abbrev Env := Reg → typ

/-! ## Emission facts -/

/-- Builtins whose operands may stay in stack slots. -/
def annotLike : external_function → Bool
  | .EF_annot .. | .EF_debug .. => true
  | _ => false

/-- A leaf location for an RTL register of type `ty`: a machine register of
the register's class, or (for annotations) a local stack slot. -/
def LeafOK (annot : Bool) (ty : typ) : loc → Prop
  | .R m => AsmgenReady.classOK ty m = true
  | .S sl _ _ => sl = .Local ∧ annot = true

/-- An LTL operand has the shape of an RTL operand, with leaves related by
`LeafOK`. -/
def argMatch (annot : Bool) (env : Env) : builtin_arg Reg → builtin_arg loc → Prop
  | .BA r, .BA l => LeafOK annot (env r) l
  | .BA_int n, .BA_int m => n = m
  | .BA_long n, .BA_long m => n = m
  | .BA_float n, .BA_float m => n = m
  | .BA_single n, .BA_single m => n = m
  | .BA_loadstack c o, .BA_loadstack c' o' => c = c' ∧ o = o'
  | .BA_addrstack o, .BA_addrstack o' => o = o'
  | .BA_loadglobal c i o, .BA_loadglobal c' i' o' => c = c' ∧ i = i' ∧ o = o'
  | .BA_addrglobal i o, .BA_addrglobal i' o' => i = i' ∧ o = o'
  | .BA_splitlong a b, .BA_splitlong c d => argMatch annot env a c ∧ argMatch annot env b d
  | .BA_addptr a b, .BA_addptr c d => argMatch annot env a c ∧ argMatch annot env b d
  | _, _ => False

def argsMatch (annot : Bool) (env : Env) : List (builtin_arg Reg) → List (builtin_arg loc) → Prop
  | [], [] => True
  | a :: as, b :: bs => argMatch annot env a b ∧ argsMatch annot env as bs
  | _, _ => False

def resMatch (env : Env) : builtin_res Reg → builtin_res mreg → Prop
  | .BR r, .BR m => AsmgenReady.classOK (env r) m = true
  | .BR_none, .BR_none => True
  | .BR_splitlong a b, .BR_splitlong c d => resMatch env a c ∧ resMatch env b d
  | _, _ => False

/-- The fixed-register constraints of the builtin hold of the LTL operands. -/
def ConstraintsHold (ef : external_function) (args : List (builtin_arg loc))
    (res : builtin_res mreg) : Prop :=
  satisfiesConstraints ((args.map ltlShape).flatMap argumentRegisters)
      (CompCert4Lean.Allocator.builtinConstraints ef).1 = true ∧
  satisfiesConstraints (resultRegisters (map_builtin_res preg_of res))
      (CompCert4Lean.Allocator.builtinConstraints ef).2 = true

/-! ## The RTL side -/

def cls (env : Env) (c : Nat) (r : Reg) : Bool :=
  CompCert4Lean.Allocator.registerClass (env r) == c

/-- An address operand the bridge's memory builtins accept. -/
def addrShape (env : Env) : builtin_arg Reg → Bool
  | .BA r => cls env 0 r
  | .BA_addrstack _ | .BA_addrglobal _ _ => true
  | .BA_addptr (.BA r) (.BA_int _) | .BA_addptr (.BA r) (.BA_long _) => cls env 0 r
  | _ => false

def regArg (env : Env) (c : Nat) : builtin_arg Reg → Bool
  | .BA r => cls env c r
  | _ => false

def regRes (env : Env) (c : Nat) : builtin_res Reg → Bool
  | .BR r => cls env c r
  | _ => false

def simpleRes : builtin_res Reg → Bool
  | .BR _ | .BR_none => true
  | _ => false

def chunkClass (env : Env) (chunk : memory_chunk) (r : Reg) : Bool :=
  (intChunk chunk && cls env 0 r) || (floatChunk chunk && cls env 1 r)

def args1 (env : Env) (c : Nat) : List (builtin_arg Reg) → Bool
  | [a] => regArg env c a
  | _ => false

def args2 (env : Env) (c : Nat) : List (builtin_arg Reg) → Bool
  | [a, b] => regArg env c a && regArg env c b
  | _ => false

def args3 (env : Env) (c : Nat) : List (builtin_arg Reg) → Bool
  | [a, b, d] => regArg env c a && regArg env c b && regArg env c d
  | _ => false

/-- The inline builtins the bridge expands on x86-64. -/
def inlineReady (env : Env) (name : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string)
    (args : List (builtin_arg Reg)) (res : builtin_res Reg) : Bool :=
  (named name ["__builtin_bswap", "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64",
    "__builtin_clz", "__builtin_clzl", "__builtin_clzll",
    "__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll",
    "__builtin_read16_reversed", "__builtin_read32_reversed"] &&
    args1 env 0 args && regRes env 0 res) ||
  (named name ["__builtin_fsqrt", "__builtin_sqrt"] &&
    args1 env 1 args && regRes env 1 res) ||
  (named name ["__builtin_fmadd", "__builtin_fmsub", "__builtin_fnmadd", "__builtin_fnmsub"] &&
    args3 env 1 args && regRes env 1 res) ||
  (named name ["__builtin_write16_reversed", "__builtin_write32_reversed"] &&
    args2 env 0 args) ||
  (named name ["__builtin_membar", "__builtin_nop", "__builtin_unreachable"] && args.isEmpty)

/-- An RTL builtin the bridge accepts once allocated. `v` is whether the
function is variadic. -/
def RTLBuiltinReady (v : Bool) (env : Env) (ef : external_function)
    (args : List (builtin_arg Reg)) (res : builtin_res Reg) : Bool :=
  simpleRes res && match ef with
  | .EF_memcpy size _ =>
      0 ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ size && match args, res with
        | [d, s], .BR_none => addrShape env d && addrShape env s
        | _, _ => false
  | .EF_vload chunk => match args, res with
      | [a], .BR r => addrShape env a && chunkClass env chunk r
      | _, _ => false
  | .EF_vstore chunk => match args, res with
      | [a, .BA r], .BR_none => addrShape env a && chunkClass env chunk r
      | _, _ => false
  | .EF_builtin name _ =>
      if stringEqual name "__builtin_va_start" then
        v && match args, res with
          | [.BA a], .BR_none => cls env 0 a
          | _, _ => false
      else inlineReady env name args res
  | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. => true
  | .EF_annot_val .. => match args, res with
      | [.BA a], .BR d => (cls env 0 a && cls env 0 d) || (cls env 1 a && cls env 1 d)
      | _, _ => false
  | _ => false

/-! ## Leaf lemmas -/

theorem classOK_int {ty : typ} {m : mreg} (h : AsmgenReady.classOK ty m = true)
    (hc : CompCert4Lean.Allocator.registerClass ty = 0) : ∃ x, preg_of m = .IR x := by
  unfold AsmgenReady.classOK AsmgenReady.regClass at h
  rw [hc] at h
  cases hp : preg_of m <;> rw [hp] at h <;> simp at h
  exact ⟨_, rfl⟩

theorem classOK_float {ty : typ} {m : mreg} (h : AsmgenReady.classOK ty m = true)
    (hc : CompCert4Lean.Allocator.registerClass ty = 1) : ∃ x, preg_of m = .FR x := by
  unfold AsmgenReady.classOK AsmgenReady.regClass at h
  rw [hc] at h
  cases hp : preg_of m <;> rw [hp] at h <;> simp at h
  exact ⟨_, rfl⟩

theorem classOK_irfr {ty : typ} {m : mreg} (h : AsmgenReady.classOK ty m = true) :
    isIR (preg_of m) = true ∨ isFR (preg_of m) = true := by
  unfold AsmgenReady.classOK AsmgenReady.regClass at h
  cases hp : preg_of m <;> rw [hp] at h <;> simp_all [isIR, isFR]

theorem cls_eq {env : Env} {c : Nat} {r : Reg} (h : cls env c r = true) :
    CompCert4Lean.Allocator.registerClass (env r) = c := by
  simpa [cls] using h

/-- Annotation operands pass the annotation check. -/
theorem annot_ok (annot : Bool) (env : Env) :
    ∀ (a : builtin_arg Reg) (b : builtin_arg loc), argMatch annot env a b →
      supportedAnnotationArg (ltlShape b) = true := by
  intro a
  induction a with
  | BA r =>
      intro b h
      cases b <;> simp only [argMatch] at h
      rename_i l
      cases l with
      | R m =>
          simp only [ltlShape, supportedAnnotationArg]
          rcases classOK_irfr (show AsmgenReady.classOK _ m = true from h) with h | h <;>
            · revert h; cases preg_of m <;> simp [isIR, isFR, supportedAnnotationArg]
      | S sl o t =>
          obtain ⟨rfl, _⟩ := (h : sl = .Local ∧ _)
          rfl
  | BA_splitlong a1 a2 ih1 ih2 =>
      intro b h
      cases b <;> simp only [argMatch] at h
      simp only [ltlShape, supportedAnnotationArg, ih1 _ h.1, ih2 _ h.2, Bool.and_self]
  | BA_addptr a1 a2 ih1 ih2 =>
      intro b h
      cases b <;> simp only [argMatch] at h
      simp only [ltlShape, supportedAnnotationArg, ih1 _ h.1, ih2 _ h.2, Bool.and_self]
  | _ =>
      intro b h
      cases b <;> simp only [argMatch] at h <;> rfl

theorem annots_ok (annot : Bool) (env : Env) :
    ∀ (as : List (builtin_arg Reg)) (bs : List (builtin_arg loc)), argsMatch annot env as bs →
      (bs.map ltlShape).all supportedAnnotationArg = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [List.map, List.all_cons, annot_ok annot env a b h.1, annots_ok annot env as bs h.2,
        Bool.and_self]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- A register leaf of a non-annotation builtin is a machine register of its class. -/
theorem leaf_reg {env : Env} {r : Reg} {l : loc} (h : LeafOK false (env r) l) :
    ∃ m, l = .R m ∧ AsmgenReady.classOK (env r) m = true := by
  cases l with
  | R m => exact ⟨m, rfl, h⟩
  | S sl o t => exact absurd h.2 (by simp)

/-- What an address operand gives the bridge. -/
theorem addr_ok {env : Env} {a : builtin_arg Reg} {b : builtin_arg loc} (ha : addrShape env a = true)
    (hm : argMatch false env a b) :
    supportedAddressArg (ltlShape b) = true ∧ (argumentRegisters (ltlShape b)).length ≤ 1 ∧
      ∀ r, addressMentions r (ltlShape b) = true → argumentRegisters (ltlShape b) = [.IR r] := by
  cases a with
  | BA r =>
      cases b <;> simp only [argMatch] at hm
      obtain ⟨m, rfl, hc⟩ := leaf_reg hm
      obtain ⟨x, hx⟩ := classOK_int hc (cls_eq ha)
      simp only [ltlShape, hx, supportedAddressArg, argumentRegisters, addressMentions]
      refine ⟨by simp, by simp, fun r h => ?_⟩
      simp at h; subst h; rfl
  | BA_addrstack _ =>
      cases b <;> simp only [argMatch] at hm
      exact ⟨rfl, by simp [ltlShape, argumentRegisters], fun r h => by simp [ltlShape, addressMentions] at h⟩
  | BA_addrglobal _ _ =>
      cases b <;> simp only [argMatch] at hm
      exact ⟨rfl, by simp [ltlShape, argumentRegisters], fun r h => by simp [ltlShape, addressMentions] at h⟩
  | BA_addptr x y =>
      cases x with
      | BA r =>
        cases y <;> simp [addrShape] at ha
        all_goals
          cases b <;> simp only [argMatch] at hm
          rename_i bx by'
          obtain ⟨h1, h2⟩ := hm
          cases bx <;> simp only [argMatch] at h1
          cases by' <;> simp only [argMatch] at h2
          rename_i l _
          obtain ⟨m, rfl, hc⟩ := leaf_reg h1
          obtain ⟨xr, hx⟩ := classOK_int hc (cls_eq ha)
          simp only [ltlShape, hx, supportedAddressArg, argumentRegisters, addressMentions,
            List.append_nil]
          refine ⟨by simp, by simp, fun r h => ?_⟩
          simp at h; subst h; rfl
      | _ => simp [addrShape] at ha
  | _ => simp [addrShape] at ha

theorem sat_head {x : preg} {rs : List preg} {e : mreg} {cs : List (Option mreg)}
    (h : satisfiesConstraints (x :: rs) (some e :: cs) = true) : x = preg_of e := by
  simp only [satisfiesConstraints, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem sat2 {rs : List preg} {a b : mreg}
    (h : satisfiesConstraints rs [some a, some b] = true) (hl : rs.length ≤ 2) :
    ∀ x ∈ rs, x = preg_of a ∨ x = preg_of b := by
  rcases rs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · intro _ h; cases h
  · simp only [satisfiesConstraints, Bool.and_eq_true, beq_iff_eq] at h
    intro w hw; simp at hw; subst hw; exact .inl h.1
  · simp only [satisfiesConstraints, Bool.and_eq_true, beq_iff_eq] at h
    intro w hw; simp at hw
    rcases hw with rfl | rfl
    · exact .inl h.1
    · exact .inr h.2.1
  · simp at hl

theorem stringEqual_eq {name : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string}
    {t : String} (h : stringEqual name t = true) :
    name = t.toUTF8.toList.foldr .String .EmptyString := by
  unfold stringEqual at h
  split at h
  · assumption
  · cases h

theorem va_start_constraints {name} (sg : signature) (h : stringEqual name "__builtin_va_start" = true) :
    CompCert4Lean.Allocator.builtinConstraints (.EF_builtin name sg) = ([some .DX], []) := by
  rw [stringEqual_eq h]
  have h1 : stringEqual ("__builtin_va_start".toUTF8.toList.foldr .String .EmptyString)
      "__builtin_negl" = false := by decide +kernel
  have h2 : stringEqual ("__builtin_va_start".toUTF8.toList.foldr .String .EmptyString)
      "__builtin_addl" = false := by decide +kernel
  have h3 : stringEqual ("__builtin_va_start".toUTF8.toList.foldr .String .EmptyString)
      "__builtin_subl" = false := by decide +kernel
  have h4 : stringEqual ("__builtin_va_start".toUTF8.toList.foldr .String .EmptyString)
      "__builtin_mull" = false := by decide +kernel
  have h5 : stringEqual ("__builtin_va_start".toUTF8.toList.foldr .String .EmptyString)
      "__builtin_va_start" = true := by decide +kernel
  simp only [CompCert4Lean.Allocator.builtinConstraints, h1, h2, h3, h4, h5, Bool.or_self,
    Bool.false_eq_true, ite_false, ite_true]

/-- A register operand of class `c`. -/
theorem regArg_ok {env : Env} {c : Nat} {a : builtin_arg Reg} {b : builtin_arg loc}
    (ha : regArg env c a = true) (hm : argMatch false env a b) :
    ∃ r m, b = .BA (.R m) ∧ AsmgenReady.classOK (env r) m = true ∧
      CompCert4Lean.Allocator.registerClass (env r) = c := by
  cases a with
  | BA r =>
      cases b <;> simp only [argMatch] at hm
      obtain ⟨m, rfl, hc⟩ := leaf_reg hm
      exact ⟨r, m, rfl, hc, cls_eq ha⟩
  | _ => simp [regArg] at ha

theorem preg_int {env : Env} {a : builtin_arg Reg} {b : builtin_arg loc}
    (ha : regArg env 0 a = true) (hm : argMatch false env a b) :
    ∃ x, ltlShape b = .BA (.IR x) := by
  obtain ⟨_, m, rfl, hc, hcl⟩ := regArg_ok ha hm
  obtain ⟨x, hx⟩ := classOK_int hc hcl
  exact ⟨x, by simp [ltlShape, hx]⟩

theorem preg_float {env : Env} {a : builtin_arg Reg} {b : builtin_arg loc}
    (ha : regArg env 1 a = true) (hm : argMatch false env a b) :
    ∃ x, ltlShape b = .BA (.FR x) := by
  obtain ⟨_, m, rfl, hc, hcl⟩ := regArg_ok ha hm
  obtain ⟨x, hx⟩ := classOK_float hc hcl
  exact ⟨x, by simp [ltlShape, hx]⟩

theorem res_int {env : Env} {r : builtin_res Reg} {m : builtin_res mreg}
    (hr : regRes env 0 r = true) (hm : resMatch env r m) :
    ∃ x, map_builtin_res preg_of m = .BR (.IR x) := by
  cases r <;> simp [regRes] at hr
  cases m <;> simp only [resMatch] at hm
  obtain ⟨x, hx⟩ := classOK_int hm (cls_eq hr)
  exact ⟨x, by simp [map_builtin_res, hx]⟩

theorem res_float {env : Env} {r : builtin_res Reg} {m : builtin_res mreg}
    (hr : regRes env 1 r = true) (hm : resMatch env r m) :
    ∃ x, map_builtin_res preg_of m = .BR (.FR x) := by
  cases r <;> simp [regRes] at hr
  cases m <;> simp only [resMatch] at hm
  obtain ⟨x, hx⟩ := classOK_float hm (cls_eq hr)
  exact ⟨x, by simp [map_builtin_res, hx]⟩

set_option maxHeartbeats 4000000 in
theorem inline_ok (env : Env) (name) (rargs : List (builtin_arg Reg)) (rres : builtin_res Reg)
    (args : List (builtin_arg loc)) (res : builtin_res mreg)
    (hr : inlineReady env name rargs rres = true) (ha : argsMatch false env rargs args)
    (hres : resMatch env rres res) :
    supportedInline name (args.map ltlShape) (map_builtin_res preg_of res) = true := by
  unfold inlineReady at hr
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (((h | h) | h) | h) | h <;> rw [Bool.and_eq_true] at h
  · obtain ⟨h0, h2⟩ := h
    rw [Bool.and_eq_true] at h0
    obtain ⟨hn, h1⟩ := h0
    rcases rargs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [args1] at h1
    rcases args with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp [argsMatch] at ha
    obtain ⟨x, hx⟩ := preg_int (by simpa [args1] using h1) ha
    obtain ⟨y, hy⟩ := res_int h2 hres
    simp [supportedInline, hn, hx, hy]
  · obtain ⟨h0, h2⟩ := h
    rw [Bool.and_eq_true] at h0
    obtain ⟨hn, h1⟩ := h0
    rcases rargs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [args1] at h1
    rcases args with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp [argsMatch] at ha
    obtain ⟨x, hx⟩ := preg_float (by simpa [args1] using h1) ha
    obtain ⟨y, hy⟩ := res_float h2 hres
    simp [supportedInline, hn, hx, hy]
  · obtain ⟨h0, h2⟩ := h
    rw [Bool.and_eq_true] at h0
    obtain ⟨hn, h1⟩ := h0
    rcases rargs with _ | ⟨a, _ | ⟨a2, _ | ⟨a3, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [args3] at h1
    rcases args with _ | ⟨b, _ | ⟨b2, _ | ⟨b3, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [argsMatch] at ha
    obtain ⟨x, hx⟩ := preg_float h1.1.1 ha.1
    obtain ⟨x2, hx2⟩ := preg_float h1.1.2 ha.2.1
    obtain ⟨x3, hx3⟩ := preg_float h1.2 ha.2.2
    obtain ⟨y, hy⟩ := res_float h2 hres
    simp [supportedInline, hn, hx, hx2, hx3, hy]
  · obtain ⟨hn, h1⟩ := h
    rcases rargs with _ | ⟨a, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩ <;> simp [args2] at h1
    rcases args with _ | ⟨b, _ | ⟨b2, _ | ⟨_, _⟩⟩⟩ <;> simp [argsMatch] at ha
    obtain ⟨x, hx⟩ := preg_int h1.1 ha.1
    obtain ⟨x2, hx2⟩ := preg_int h1.2 ha.2
    simp [supportedInline, hn, hx, hx2]
  · obtain ⟨hn, h1⟩ := h
    rcases rargs with _ | ⟨_, _⟩ <;> simp at h1
    rcases args with _ | ⟨_, _⟩ <;> simp [argsMatch] at ha
    simp [supportedInline, hn]

theorem preg_ne (a b : ireg) (m : mreg) (ha : preg_of m = .IR a) (hab : a ≠ b) :
    preg_of m ≠ .IR b := by
  rw [ha]; intro h; cases h; exact hab rfl

set_option maxHeartbeats 8000000 in
/-- **Allocated builtins pass the bridge's check.** An LTL builtin whose
operands and result match a ready RTL builtin leaf by leaf, and whose fixed
registers are the ones `builtinConstraints` asks for, passes `builtinOK`. -/
theorem builtinOK_of_match (v : Bool) (env : Env) (ef : external_function)
    (rargs : List (builtin_arg Reg)) (rres : builtin_res Reg)
    (args : List (builtin_arg loc)) (res : builtin_res mreg)
    (hr : RTLBuiltinReady v env ef rargs rres = true)
    (ha : argsMatch (annotLike ef) env rargs args) (hres : resMatch env rres res)
    (hc : ConstraintsHold ef args res) : builtinOK v ef args res = true := by
  unfold RTLBuiltinReady at hr
  rw [Bool.and_eq_true] at hr
  obtain ⟨hs, hr⟩ := hr
  have hnd : nodup (resultRegisters (map_builtin_res preg_of res)) = true := by
    cases rres <;> simp [simpleRes] at hs <;> cases res <;> simp [resMatch] at hres <;> rfl
  obtain ⟨hc1, hc2⟩ := hc
  unfold builtinOK builtinCompatible
  simp only [hnd, hc1, hc2, Bool.true_and]
  cases ef with
  | EF_memcpy size al =>
      dsimp only at hr ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨hsz, hr⟩ := hr
      rcases rargs with _ | ⟨d, _ | ⟨s', _ | ⟨_, _⟩⟩⟩ <;> try simp at hr
      cases rres <;> try simp at hr
      rcases args with _ | ⟨bd, _ | ⟨bs, _ | ⟨_, _⟩⟩⟩ <;> try simp [argsMatch] at ha
      cases res <;> try simp [resMatch] at hres
      obtain ⟨sd, ld, md⟩ := addr_ok hr.1 ha.1
      obtain ⟨ss, ls, ms⟩ := addr_ok hr.2 ha.2
      simp only [List.map, map_builtin_res, sd, ss, Bool.true_and, decide_eq_true_eq, hsz]
      simp only [List.map, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        CompCert4Lean.Allocator.builtinConstraints] at hc1
      by_cases hle : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ size ≤ 32
      · rw [if_pos hle] at hc1
        rw [if_pos hle]
        have hm := sat2 hc1 (by simp; omega)
        have nm : ∀ (b : builtin_arg loc),
            (∀ r, addressMentions r (ltlShape b) = true → argumentRegisters (ltlShape b) = [.IR r]) →
            (∀ x ∈ argumentRegisters (ltlShape b), x = preg_of .AX ∨ x = preg_of .DX) →
            addressMentions .RCX (ltlShape b) = false := by
          intro b hmb hx
          cases h : addressMentions .RCX (ltlShape b)
          · rfl
          · have := hx (.IR .RCX) (by rw [hmb _ h]; simp)
            rcases this with h | h <;> exact absurd h (by decide)
        rw [nm bd md (fun x hx => hm x (List.mem_append_left _ hx)),
          nm bs ms (fun x hx => hm x (List.mem_append_right _ hx))]
        rfl
      · rw [if_neg hle] at hc1
        rw [if_neg hle]
        have : addressMentions .RSI (ltlShape bd) = false := by
          cases h : addressMentions .RSI (ltlShape bd)
          · rfl
          · rw [md _ h] at hc1
            have := sat_head hc1
            exact absurd this (by decide)
        simp [this]
  | EF_vload chunk =>
      dsimp only at hr ⊢
      rcases rargs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try simp at hr
      cases rres <;> try simp at hr
      rcases args with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> try simp [argsMatch] at ha
      cases res <;> try simp [resMatch] at hres
      rename_i r m
      obtain ⟨sb, _, _⟩ := addr_ok hr.1 ha
      simp only [List.map, sb, Bool.true_and, map_builtin_res]
      have hk := hr.2
      unfold chunkClass at hk
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with ⟨hi, hcl⟩ | ⟨hf, hcl⟩
      · obtain ⟨x, hx⟩ := classOK_int hres (cls_eq hcl)
        simp [hx, supportedVloadResult, hi]
      · obtain ⟨x, hx⟩ := classOK_float hres (cls_eq hcl)
        simp [hx, supportedVloadResult, hf]
  | EF_vstore chunk =>
      dsimp only at hr ⊢
      rcases rargs with _ | ⟨a, _ | ⟨av, _ | ⟨_, _⟩⟩⟩ <;> try simp at hr
      cases av <;> try simp at hr
      cases rres <;> try simp at hr
      rename_i r
      rcases args with _ | ⟨b, _ | ⟨bv, _ | ⟨_, _⟩⟩⟩ <;> try simp [argsMatch] at ha
      cases res <;> try simp [resMatch] at hres
      obtain ⟨sb, _, _⟩ := addr_ok hr.1 ha.1
      have hv := ha.2
      cases bv <;> simp only [argMatch] at hv
      obtain ⟨m, rfl, hcm⟩ := leaf_reg hv
      simp only [List.map, sb, Bool.true_and, ltlShape, map_builtin_res]
      have hk := hr.2
      unfold chunkClass at hk
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with ⟨hi, hcl⟩ | ⟨hf, hcl⟩
      · obtain ⟨x, hx⟩ := classOK_int hcm (cls_eq hcl)
        simp [hx, hi]
      · obtain ⟨x, hx⟩ := classOK_float hcm (cls_eq hcl)
        simp [hx, hf]
  | EF_builtin name sg =>
      dsimp only at hr ⊢
      by_cases hn : stringEqual name "__builtin_va_start" = true
      · simp only [hn, ite_true, Bool.and_eq_true] at hr ⊢
        refine ⟨hr.1, ?_⟩
        have hr := hr.2
        rcases rargs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try simp at hr
        cases a <;> try simp at hr
        cases rres <;> try simp at hr
        rcases args with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> try simp [argsMatch] at ha
        cases res <;> try simp [resMatch] at hres
        cases b <;> simp only [argMatch] at ha
        obtain ⟨m, rfl, _⟩ := leaf_reg ha
        rw [va_start_constraints sg hn] at hc1
        simp only [List.map, ltlShape, List.flatMap_cons, List.flatMap_nil, argumentRegisters,
          List.append_nil] at hc1
        have := sat_head hc1
        simp only [List.map, ltlShape, map_builtin_res, this]
        rfl
      · simp only [hn, Bool.false_eq_true, ite_false] at hr ⊢
        exact inline_ok env name rargs rres args res hr ha hres
  | EF_annot _ _ _ => exact annots_ok _ env rargs args ha
  | EF_debug _ _ _ => exact annots_ok _ env rargs args ha
  | EF_inline_asm _ _ _ =>
      dsimp only at hr ⊢
      simp only [annots_ok _ env rargs args ha, Bool.true_and]
      cases rres <;> simp [simpleRes] at hs <;> cases res <;> try simp [resMatch] at hres
      · rename_i r m
        rcases classOK_irfr hres with h | h <;> simp [resultRegisters, map_builtin_res, h]
      · rfl
  | EF_annot_val _ _ _ =>
      dsimp only at hr ⊢
      rcases rargs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try simp at hr
      cases a <;> try simp at hr
      cases rres <;> try simp at hr
      rcases args with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> try simp [argsMatch] at ha
      cases res <;> try simp [resMatch] at hres
      cases b <;> simp only [argMatch] at ha
      obtain ⟨m, rfl, hcm⟩ := leaf_reg ha
      try simp only [Bool.or_eq_true, Bool.and_eq_true] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨x, hx⟩ := classOK_int hcm (cls_eq h1)
        obtain ⟨y, hy⟩ := classOK_int hres (cls_eq h2)
        simp [List.map, ltlShape, map_builtin_res, hx, hy]
      · obtain ⟨x, hx⟩ := classOK_float hcm (cls_eq h1)
        obtain ⟨y, hy⟩ := classOK_float hres (cls_eq h2)
        simp [List.map, ltlShape, map_builtin_res, hx, hy]
  | _ => simp at hr

/-! ## Functions -/

/-- Every RTL builtin of `f` is ready. -/
def RTLBuiltinsReady (f : CompCert4Lean.Backend.RTL.function) (env : Env) : Prop :=
  ∀ pc ef args res s, CompCert4Lean.Lib.Maps.PTree.get pc f.fn_code =
      some (.Ibuiltin ef args res s) →
    RTLBuiltinReady f.fn_sig.sig_cc.cc_vararg.isSome env ef args res = true

/-- `RTLBuiltinsReady`, as a check (`--allocator-report` field `rtlBuiltinsReady`). -/
def rtlBuiltinsReadyB (f : CompCert4Lean.Backend.RTL.function) (env : Env) : Bool :=
  (CompCert4Lean.Lib.Maps.PTree.elements f.fn_code).all fun
    | (_, .Ibuiltin ef args res _) =>
        RTLBuiltinReady f.fn_sig.sig_cc.cc_vararg.isSome env ef args res
    | _ => true

theorem rtlBuiltinsReady_of_check (f : CompCert4Lean.Backend.RTL.function) (env : Env)
    (h : rtlBuiltinsReadyB f env = true) : RTLBuiltinsReady f env := by
  intro pc ef args res s hpc
  have hm := CompCert4Lean.Lib.Maps.PTree.elements_correct_proof f.fn_code pc hpc
  exact List.all_eq_true.mp h _ hm

/-! ## The emission interface

These restate, with no dependency on the emission proofs, the facts the
allocator's emission establishes for each `Lbuiltin` (`BuiltinFacts`'s
`EmittedBuiltinOK`, with the class fact E2'). -/

def isDebugEF : external_function → Bool
  | .EF_debug .. => true
  | _ => false

/-- (E2, E2') A leaf location `l` standing for RTL register `r`. -/
def ELeafC (env : Env) (annot : Bool) (r : Reg) (l : loc) : Prop :=
  l ≠ .R .FP0 ∧ (∀ sl ofs ty, l = .S sl ofs ty → sl = .Local) ∧
    (annot = false → ∃ m, l = .R m) ∧
    ∀ m, l = .R m → CompCert4Lean.Allocator.machineClass m =
      CompCert4Lean.Allocator.registerClass (env r)

/-- (E2, E2') A result register `m` standing for RTL register `r`. -/
def EResC (env : Env) (r : Reg) (m : mreg) : Prop :=
  m ≠ .FP0 ∧ CompCert4Lean.Allocator.machineClass m =
    CompCert4Lean.Allocator.registerClass (env r)

/-- Same shape, leaves related by `P`. -/
def argMatchP (P : Reg → loc → Prop) : builtin_arg Reg → builtin_arg loc → Prop
  | .BA r, .BA l => P r l
  | .BA_int n, .BA_int m => n = m
  | .BA_long n, .BA_long m => n = m
  | .BA_float n, .BA_float m => n = m
  | .BA_single n, .BA_single m => n = m
  | .BA_loadstack c o, .BA_loadstack c' o' => c = c' ∧ o = o'
  | .BA_addrstack o, .BA_addrstack o' => o = o'
  | .BA_loadglobal c i o, .BA_loadglobal c' i' o' => c = c' ∧ i = i' ∧ o = o'
  | .BA_addrglobal i o, .BA_addrglobal i' o' => i = i' ∧ o = o'
  | .BA_splitlong a b, .BA_splitlong c d => argMatchP P a c ∧ argMatchP P b d
  | .BA_addptr a b, .BA_addptr c d => argMatchP P a c ∧ argMatchP P b d
  | _, _ => False

def argsMatchP (P : Reg → loc → Prop) : List (builtin_arg Reg) → List (builtin_arg loc) → Prop
  | [], [] => True
  | a :: as, b :: bs => argMatchP P a b ∧ argsMatchP P as bs
  | _, _ => False

def resMatchP (P : Reg → mreg → Prop) : builtin_res Reg → builtin_res mreg → Prop
  | .BR r, .BR m => P r m
  | .BR_none, .BR_none => True
  | .BR_splitlong a b, .BR_splitlong c d => resMatchP P a c ∧ resMatchP P b d
  | _, _ => False

/-- (E3) Every position that `cs` pins to `m` holds `m`. -/
def PinnedLocs (ls : List loc) (cs : List (Option mreg)) : Prop :=
  ∀ (i : Nat) l m, ls[i]? = some l → cs[i]? = some (some m) → l = .R m

def PinnedRegs (rs : List mreg) (cs : List (Option mreg)) : Prop :=
  ∀ (i : Nat) r m, rs[i]? = some r → cs[i]? = some (some m) → r = m

/-- (E2, E2') A leaf location `l` of an emitted builtin `ef`, standing for RTL register `r`:
the register's class, unless `l` is a register `ef` pins. -/
def ELeaf (env : Env) (ef : external_function) (annot : Bool) (r : Reg) (l : loc) : Prop :=
  l ≠ .R .FP0 ∧ (∀ sl ofs ty, l = .S sl ofs ty → sl = .Local) ∧
    (annot = false → ∃ m, l = .R m) ∧
    ∀ m, l = .R m → CompCert4Lean.Allocator.machineClass m =
      CompCert4Lean.Allocator.registerClass (env r) ∨
        some m ∈ (CompCert4Lean.Allocator.builtinConstraints ef).1

/-- The emission facts for one allocated function (E1–E3, E2'): its signature is
the source's, and each LTL builtin comes from an RTL builtin of the source with
the same shapes (for `EF_debug`, on a sublist of the RTL arguments), with
`ELeafC`/`EResC` leaves and the pinned registers at the pinned positions. -/
def EmissionMatches (f : CompCert4Lean.Backend.RTL.function) (env : Env)
    (tf : CompCert4Lean.Backend.LTL.function) : Prop :=
  tf.fn_sig = f.fn_sig ∧
  ∀ pc (L : List CompCert4Lean.Backend.LTL.instruction),
    CompCert4Lean.Lib.Maps.PTree.get pc tf.fn_code = some L →
    ∀ ef args res, CompCert4Lean.Backend.LTL.instruction.Lbuiltin ef args res ∈ L →
      ∃ rargs rres s pc', CompCert4Lean.Lib.Maps.PTree.get pc' f.fn_code =
          some (.Ibuiltin ef rargs rres s) ∧
        (∃ rargs', rargs'.Sublist rargs ∧ (isDebugEF ef = false → rargs' = rargs) ∧
          argsMatchP (ELeaf env ef (annotLike ef)) rargs' args) ∧
        resMatchP (fun _ m => m ≠ .FP0) rres res ∧
        (∀ r m, rres = .BR r → res = .BR m →
          CompCert4Lean.Allocator.machineClass m = CompCert4Lean.Allocator.registerClass (env r) ∨
            some m ∈ (CompCert4Lean.Allocator.builtinConstraints ef).2) ∧
        PinnedLocs (params_of_builtin_args args) (CompCert4Lean.Allocator.builtinConstraints ef).1 ∧
        PinnedRegs (params_of_builtin_res res) (CompCert4Lean.Allocator.builtinConstraints ef).2

theorem classOK_of_class {ty : typ} {m : mreg} (h0 : m ≠ .FP0)
    (h : CompCert4Lean.Allocator.machineClass m = CompCert4Lean.Allocator.registerClass ty) :
    AsmgenReady.classOK ty m = true := by
  unfold AsmgenReady.classOK AsmgenReady.regClass
  rw [← h]
  cases m <;> first | rfl | exact absurd rfl h0

theorem leaf_conv {env : Env} {annot : Bool} {r : Reg} {l : loc} (h : ELeafC env annot r l) :
    LeafOK annot (env r) l := by
  obtain ⟨h0, hs, hr, hc⟩ := h
  cases l with
  | R m => exact classOK_of_class (fun e => h0 (by rw [e])) (hc m rfl)
  | S sl o t =>
      refine ⟨hs sl o t rfl, ?_⟩
      cases annot
      · obtain ⟨m, hm⟩ := hr rfl; cases hm
      · rfl

theorem arg_conv {env : Env} {annot : Bool} :
    ∀ (a : builtin_arg Reg) (b : builtin_arg loc), argMatchP (ELeafC env annot) a b →
      argMatch annot env a b := by
  intro a
  induction a with
  | BA r =>
      intro b h; cases b <;> simp only [argMatchP, argMatch] at h ⊢ <;>
        first | exact leaf_conv h | exact h
  | BA_splitlong a1 a2 ih1 ih2 | BA_addptr a1 a2 ih1 ih2 =>
      intro b h; cases b <;> simp only [argMatchP, argMatch] at h ⊢ <;>
        first | exact ⟨ih1 _ h.1, ih2 _ h.2⟩ | exact h
  | _ => intro b h; cases b <;> simp only [argMatchP, argMatch] at h ⊢ <;> exact h

theorem args_conv {env : Env} {annot : Bool} :
    ∀ (a : List (builtin_arg Reg)) (b : List (builtin_arg loc)),
      argsMatchP (ELeafC env annot) a b → argsMatch annot env a b
  | [], [], _ => trivial
  | a :: as, b :: bs, h => ⟨arg_conv a b h.1, args_conv as bs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem res_conv {env : Env} :
    ∀ (a : builtin_res Reg) (b : builtin_res mreg), resMatchP (EResC env) a b → resMatch env a b
  | .BR _, .BR _, h => classOK_of_class h.1 h.2
  | .BR_none, .BR_none, _ => trivial
  | .BR_splitlong a1 a2, .BR_splitlong b1 b2, h => ⟨res_conv a1 b1 h.1, res_conv a2 b2 h.2⟩
  | .BR _, .BR_none, h | .BR _, .BR_splitlong .., h | .BR_none, .BR _, h
  | .BR_none, .BR_splitlong .., h | .BR_splitlong .., .BR _, h
  | .BR_splitlong .., .BR_none, h => h.elim

/-- Without annotation leaves, every leaf is a register, and the bridge's
register list is the leaves'. -/
theorem arg_regs {env : Env} :
    ∀ (a : builtin_arg Reg) (b : builtin_arg loc), argMatchP (ELeafC env false) a b →
      ∃ ms : List mreg, params_of_builtin_arg b = ms.map .R ∧
        argumentRegisters (ltlShape b) = ms.map preg_of := by
  intro a
  induction a with
  | BA r =>
      intro b h; cases b <;> simp only [argMatchP] at h
      obtain ⟨m, rfl⟩ := h.2.2.1 rfl
      exact ⟨[m], rfl, rfl⟩
  | BA_splitlong a1 a2 ih1 ih2 | BA_addptr a1 a2 ih1 ih2 =>
      intro b h; cases b <;> simp only [argMatchP] at h
      all_goals
        obtain ⟨m1, h1, k1⟩ := ih1 _ h.1
        obtain ⟨m2, h2, k2⟩ := ih2 _ h.2
        exact ⟨m1 ++ m2, by simp [params_of_builtin_arg, h1, h2],
          by simp [ltlShape, argumentRegisters, k1, k2]⟩
  | _ =>
      intro b h; cases b <;> simp only [argMatchP] at h
      all_goals exact ⟨[], rfl, rfl⟩

theorem args_regs {env : Env} :
    ∀ (a : List (builtin_arg Reg)) (b : List (builtin_arg loc)),
      argsMatchP (ELeafC env false) a b →
      ∃ ms : List mreg, params_of_builtin_args b = ms.map .R ∧
        (b.map ltlShape).flatMap argumentRegisters = ms.map preg_of
  | [], [], _ => ⟨[], rfl, rfl⟩
  | a :: as, b :: bs, h => by
      obtain ⟨m1, h1, k1⟩ := arg_regs a b h.1
      obtain ⟨m2, h2, k2⟩ := args_regs as bs h.2
      refine ⟨m1 ++ m2, ?_, ?_⟩
      · simp only [params_of_builtin_args, List.foldr_cons] at h2 ⊢
        rw [h2, h1]; simp
      · simp [k1, k2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem res_regs (r : builtin_res mreg) :
    resultRegisters (map_builtin_res preg_of r) = (params_of_builtin_res r).map preg_of := by
  induction r with
  | BR _ => rfl
  | BR_none => rfl
  | BR_splitlong _ _ ih1 ih2 => simp [map_builtin_res, resultRegisters, params_of_builtin_res, ih1, ih2]

theorem pinnedRegs_of_locs {ms : List mreg} {cs : List (Option mreg)}
    (h : PinnedLocs (ms.map .R) cs) : PinnedRegs ms cs := by
  intro i r m hr hc
  have := h i (.R r) m (by simp [hr]) hc
  cases this; rfl

theorem pinned_sat : ∀ (ms : List mreg) (cs : List (Option mreg)), PinnedRegs ms cs →
    satisfiesConstraints (ms.map preg_of) cs = true
  | [], cs, _ => by cases cs <;> rfl
  | _ :: _, [], _ => rfl
  | m :: ms, c :: cs, h => by
      simp only [List.map_cons, satisfiesConstraints, Bool.and_eq_true]
      refine ⟨?_, pinned_sat ms cs fun i r m' hr hc => h (i + 1) r m' hr hc⟩
      cases c with
      | none => rfl
      | some e => have := h 0 m e rfl rfl; subst this; simp

theorem annot_constraints {ef : external_function} (h : annotLike ef = true) :
    (CompCert4Lean.Allocator.builtinConstraints ef).1 = [] := by
  cases ef <;> first | rfl | simp [annotLike] at h

theorem ready_debug {v : Bool} {env : Env} {ef : external_function} (h : isDebugEF ef = true)
    (a a' : List (builtin_arg Reg)) (r : builtin_res Reg) :
    RTLBuiltinReady v env ef a r = RTLBuiltinReady v env ef a' r := by
  cases ef <;> first | rfl | simp [isDebugEF] at h

theorem constraints_of_pinned {env : Env} {ef : external_function}
    {rargs : List (builtin_arg Reg)} {args : List (builtin_arg loc)} {res : builtin_res mreg}
    (ha : argsMatchP (ELeafC env (annotLike ef)) rargs args)
    (h1 : PinnedLocs (params_of_builtin_args args) (CompCert4Lean.Allocator.builtinConstraints ef).1)
    (h2 : PinnedRegs (params_of_builtin_res res) (CompCert4Lean.Allocator.builtinConstraints ef).2) :
    ConstraintsHold ef args res := by
  refine ⟨?_, by rw [res_regs]; exact pinned_sat _ _ h2⟩
  cases hn : annotLike ef
  · rw [hn] at ha
    obtain ⟨ms, hp, hr⟩ := args_regs rargs args ha
    rw [hr]
    rw [hp] at h1
    exact pinned_sat _ _ (pinnedRegs_of_locs h1)
  · rw [annot_constraints hn]
    cases (args.map ltlShape).flatMap argumentRegisters <;> rfl

/-! ## Pinned leaves

`EmittedBuiltinOK` gives a register leaf its RTL register's class unless the
builtin pins it. Every pinned register is an integer register, and the only
ready builtins with pinned arguments (`EF_memcpy`, `__builtin_va_start`) have
integer-class argument registers; no ready builtin pins its result. -/

abbrev bc := CompCert4Lean.Allocator.builtinConstraints

theorem pins_int (ef : external_function) (m : mreg) (h : some m ∈ (bc ef).1) :
    CompCert4Lean.Allocator.machineClass m = 0 := by
  cases ef <;> simp only [bc, CompCert4Lean.Allocator.builtinConstraints] at h
  all_goals (repeat' split at h)
  all_goals simp only [List.mem_cons, List.mem_nil_iff, Option.some.injEq, or_false,
    List.not_mem_nil] at h
  all_goals (rcases h with rfl | rfl | rfl | rfl <;> rfl)

theorem addr_params {env : Env} : ∀ (a : builtin_arg Reg), addrShape env a = true →
    ∀ r ∈ params_of_builtin_arg a, CompCert4Lean.Allocator.registerClass (env r) = 0 := by
  intro a h r hr
  cases a with
  | BA x => simp only [params_of_builtin_arg, List.mem_singleton] at hr; subst hr; exact cls_eq h
  | BA_addptr a1 a2 =>
      cases a1 <;> simp only [addrShape, Bool.false_eq_true] at h
      cases a2 <;> simp only [addrShape, Bool.false_eq_true] at h <;>
        (simp only [params_of_builtin_arg, List.append_nil, List.mem_singleton] at hr
         subst hr; exact cls_eq h)
  | BA_addrstack _ | BA_addrglobal _ _ => simp [params_of_builtin_arg] at hr
  | _ => simp only [addrShape, Bool.false_eq_true] at h

def inlineNames : List String :=
  ["__builtin_bswap", "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64",
    "__builtin_clz", "__builtin_clzl", "__builtin_clzll",
    "__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll",
    "__builtin_read16_reversed", "__builtin_read32_reversed"] ++
  ["__builtin_fsqrt", "__builtin_sqrt"] ++
  ["__builtin_fmadd", "__builtin_fmsub", "__builtin_fnmadd", "__builtin_fnmsub"] ++
  ["__builtin_write16_reversed", "__builtin_write32_reversed"] ++
  ["__builtin_membar", "__builtin_nop", "__builtin_unreachable"]

theorem inline_named {env : Env} {name} {args : List (builtin_arg Reg)} {res : builtin_res Reg}
    (h : inlineReady env name args res = true) : named name inlineNames = true := by
  unfold inlineReady at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  have e : ∀ l1 l2, named name (l1 ++ l2) = (named name l1 || named name l2) := by
    intro l1 l2; simp [named, List.any_append]
  simp only [inlineNames, e, Bool.or_eq_true]
  rcases h with ((((⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

theorem not_named {name} {t : String} (h : stringEqual name t = true)
    (hn : named (t.toUTF8.toList.foldr .String .EmptyString) inlineNames = false) :
    named name inlineNames = false := by
  rw [stringEqual_eq h]; exact hn

theorem ready_pins {v : Bool} {env : Env} {ef : external_function} {rargs : List (builtin_arg Reg)}
    {rres : builtin_res Reg} (h : RTLBuiltinReady v env ef rargs rres = true) :
    (bc ef).2 = [] ∧ ((bc ef).1 ≠ [] →
      ∀ r ∈ params_of_builtin_args rargs, CompCert4Lean.Allocator.registerClass (env r) = 0) := by
  unfold RTLBuiltinReady at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  cases ef with
  | EF_memcpy size al =>
      refine ⟨by simp only [bc, CompCert4Lean.Allocator.builtinConstraints]; split <;> rfl, ?_⟩
      intro _ r hr
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      match rargs, rres, h with
      | [d, s'], .BR_none, ⟨_, h⟩ =>
        simp only [Bool.and_eq_true] at h
        simp only [params_of_builtin_args, List.foldr_cons, List.foldr_nil, List.append_nil,
          List.mem_append] at hr
        rcases hr with hr | hr
        · exact addr_params d h.1 r hr
        · exact addr_params s' h.2 r hr
  | EF_builtin name sg =>
      dsimp only at h
      by_cases hv : stringEqual name "__builtin_va_start" = true
      · simp only [bc]
        rw [va_start_constraints sg hv]
        refine ⟨rfl, fun _ r hr => ?_⟩
        simp only [hv, ite_true, Bool.and_eq_true] at h
        obtain ⟨_, h⟩ := h
        rcases rargs with _ | ⟨a, _ | ⟨b, l⟩⟩
        · simp [params_of_builtin_args] at hr
        · cases a <;> cases rres <;> simp only [Bool.false_eq_true] at h
          simp only [params_of_builtin_args, params_of_builtin_arg, List.foldr_cons, List.foldr_nil,
            List.append_nil, List.mem_singleton] at hr
          subst hr; exact cls_eq h
        · cases rres <;> simp only [Bool.false_eq_true] at h
      · simp only [hv, Bool.false_eq_true, ite_false] at h
        have hn := inline_named h
        have k : ∀ t : String, named (t.toUTF8.toList.foldr .String .EmptyString) inlineNames = false →
            stringEqual name t = false := by
          intro t ht
          cases e : stringEqual name t
          · rfl
          · rw [not_named e ht] at hn; cases hn
        have k1 := k "__builtin_negl" (by decide +kernel)
        have k2 := k "__builtin_addl" (by decide +kernel)
        have k3 := k "__builtin_subl" (by decide +kernel)
        have k4 := k "__builtin_mull" (by decide +kernel)
        have hv' : stringEqual name "__builtin_va_start" = false := by simpa using hv
        simp only [bc, CompCert4Lean.Allocator.builtinConstraints, k1, k2, k3, k4, hv',
          Bool.or_self, Bool.false_eq_true, ite_false]
        simp
  | _ => simp [bc, CompCert4Lean.Allocator.builtinConstraints]

theorem leafC_of {env : Env} {ef : external_function} {annot : Bool} {r : Reg} {l : loc}
    (h : ELeaf env ef annot r l)
    (hq : (bc ef).1 ≠ [] → CompCert4Lean.Allocator.registerClass (env r) = 0) :
    ELeafC env annot r l := by
  obtain ⟨h0, hs, hr, hc⟩ := h
  refine ⟨h0, hs, hr, fun m hm => ?_⟩
  rcases hc m hm with e | hp
  · exact e
  · rw [pins_int ef m hp, hq (List.ne_nil_of_mem hp)]

theorem argC_of {env : Env} {ef : external_function} {annot : Bool} :
    ∀ (a : builtin_arg Reg) (b : builtin_arg loc), argMatchP (ELeaf env ef annot) a b →
      ((bc ef).1 ≠ [] → ∀ r ∈ params_of_builtin_arg a,
        CompCert4Lean.Allocator.registerClass (env r) = 0) →
      argMatchP (ELeafC env annot) a b := by
  intro a
  induction a with
  | BA r =>
      intro b h hq; cases b <;> simp only [argMatchP] at h ⊢ <;>
        first | exact leafC_of h (fun e => hq e r (by simp [params_of_builtin_arg])) | exact h
  | BA_splitlong a1 a2 ih1 ih2 | BA_addptr a1 a2 ih1 ih2 =>
      intro b h hq; cases b <;> simp only [argMatchP] at h ⊢ <;>
        first
          | exact ⟨ih1 _ h.1 (fun e r hr => hq e r (by simp [params_of_builtin_arg, hr])),
              ih2 _ h.2 (fun e r hr => hq e r (by simp [params_of_builtin_arg, hr]))⟩
          | exact h
  | _ => intro b h _; cases b <;> simp only [argMatchP] at h ⊢ <;> exact h

theorem argsC_of {env : Env} {ef : external_function} {annot : Bool} :
    ∀ (a : List (builtin_arg Reg)) (b : List (builtin_arg loc)),
      argsMatchP (ELeaf env ef annot) a b →
      ((bc ef).1 ≠ [] → ∀ r ∈ params_of_builtin_args a,
        CompCert4Lean.Allocator.registerClass (env r) = 0) →
      argsMatchP (ELeafC env annot) a b
  | [], [], _, _ => trivial
  | a :: as, b :: bs, h, hq =>
      ⟨argC_of a b h.1 (fun e r hr => hq e r (by simp [params_of_builtin_args, hr])),
        argsC_of as bs h.2 (fun e r hr => hq e r (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hr ⊢
          exact .inr hr))⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem resC_of {env : Env} {ef : external_function} {rres : builtin_res Reg} {res : builtin_res mreg}
    (hs : simpleRes rres = true) (hr : resMatchP (fun _ m => m ≠ .FP0) rres res)
    (hc : ∀ r m, rres = .BR r → res = .BR m →
      CompCert4Lean.Allocator.machineClass m = CompCert4Lean.Allocator.registerClass (env r) ∨
        some m ∈ (bc ef).2)
    (h2 : (bc ef).2 = []) : resMatchP (EResC env) rres res := by
  match rres, res, hs, hr with
  | .BR r, .BR m, _, hr =>
      refine ⟨hr, ?_⟩
      rcases hc r m rfl rfl with e | e
      · exact e
      · rw [h2] at e; cases e
  | .BR_none, .BR_none, _, _ => trivial

theorem ready_simple {v : Bool} {env : Env} {ef : external_function} {a : List (builtin_arg Reg)}
    {r : builtin_res Reg} (h : RTLBuiltinReady v env ef a r = true) : simpleRes r = true := by
  unfold RTLBuiltinReady at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- **`LTLBuiltinsOK` of allocated code**, from RTL readiness and the emission
facts. -/
theorem ltlBuiltinsOK_of_emission (f : CompCert4Lean.Backend.RTL.function) (env : Env)
    (tf : CompCert4Lean.Backend.LTL.function) (hf : RTLBuiltinsReady f env)
    (he : EmissionMatches f env tf) : LTLBuiltinsOK tf = true := by
  obtain ⟨hsig, he⟩ := he
  unfold LTLBuiltinsOK
  apply List.all_eq_true.mpr
  rintro ⟨pc, block⟩ hm
  have hget := CompCert4Lean.Lib.Maps.PTree.elements_complete_proof tf.fn_code pc block hm
  apply List.all_eq_true.mpr
  intro i hi
  cases i with
  | Lbuiltin ef args res =>
      obtain ⟨rargs, rres, s, pc', hpc, ⟨rargs', _, hd, ha⟩, hr, hrc, h1, h2⟩ :=
        he pc block hget ef args res hi
      have hready : RTLBuiltinReady f.fn_sig.sig_cc.cc_vararg.isSome env ef rargs' rres = true := by
        cases hdb : isDebugEF ef
        · rw [hd hdb]; exact hf pc' ef rargs rres s hpc
        · rw [ready_debug hdb rargs' rargs]; exact hf pc' ef rargs rres s hpc
      obtain ⟨hp2, hp1⟩ := ready_pins hready
      have ha := argsC_of rargs' args ha hp1
      have hr := resC_of (ready_simple hready) hr hrc hp2
      rw [hsig]
      exact builtinOK_of_match _ env ef rargs' rres args res hready (args_conv _ _ ha)
        (res_conv _ _ hr) (constraints_of_pinned ha h1 h2)
  | _ => rfl

end CompCert4Lean.Allocator.Complete.BridgeAllocation