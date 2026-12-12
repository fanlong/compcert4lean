import CompCert4Lean.Allocator.KeyTypesProof
import CompCert4Lean.Allocator.ShapeProof

set_option autoImplicit false

/-!
# Allocator facts for `KeyTypesProof.SlotTypePremises`

* `keyDest_not_slot`: the variable an instruction gives the block's RTL result to is coloured
  with a register (emission needs a register for an operation, load or builtin result; a call
  result is a fixed machine register). So `SlotTypePremises.res` holds vacuously.
-/

namespace CompCert4Lean.Allocator.KeyTypesFacts

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator BudgetAnnotation ShapeKeys KeyTraceProof KeyTypesProof
open CompCert4Lean.Config (CompilerConfig)

theorem emitsAll_mem {c : Coloring} :
    ∀ {xs : List XInstruction} {slot : Nat} {code : List LTL.instruction} {slot' : Nat},
      EntryPremises.EmitsAll c xs slot code slot' → ∀ x ∈ xs,
        ∃ n r, emitInstruction c x n = .ok r
  | _, _, _, _, .nil _, x, hx => by cases hx
  | _, _, _, _, .cons ins rest slot middle slot' first others h1 h2, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, _, h1⟩
      · exact emitsAll_mem h2 x hx

theorem allocatedRegister_reg {c : Coloring} {d : Nat} {m : mreg}
    (h : allocatedRegister c d = .ok m) : c.locations[d]? = some (.R m) := by
  unfold allocatedRegister allocatedLocation at h
  cases hl : c.locations[d]? with
  | none => simp [hl, bind, Except.bind] at h
  | some l =>
      cases l with
      | R m' =>
          simp [hl, bind, Except.bind, pure, Except.pure] at h
          rw [h]
      | S => simp [hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem slotVar_of_reg {t : Trace} {d : Nat} {m : mreg} (h : t.coloring.locations[d]? = some (.R m)) :
    slotVar t d = false := by
  simp [slotVar, h]

theorem emit_dest_reg {c : Coloring} {x : XInstruction} {n : Nat} {r} {d : Nat}
    (h : emitInstruction c x n = .ok r) (hd : keyDest x = some d)
    (hcall : ∀ sg tg as rs, x = .call sg tg as rs → False) :
    ∃ m, c.locations[d]? = some (.R m) := by
  cases x with
  | op op as d' =>
      simp only [keyDest, Option.some.injEq] at hd; subst hd
      simp only [emitInstruction, bind, Except.bind] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i m hm
      exact ⟨m, allocatedRegister_reg hm⟩
  | load ch a as d' =>
      simp only [keyDest, Option.some.injEq] at hd; subst hd
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i m hm
      exact ⟨m, allocatedRegister_reg hm⟩
  | builtin ef as res =>
      cases res with
      | BR v =>
          simp only [keyDest, Option.some.injEq] at hd; subst hd
          simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          split at h
          · cases h
          rename_i br hbr
          simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at hbr
          split at hbr
          · cases hbr
          rename_i m hm
          exact ⟨m, allocatedRegister_reg hm⟩
      | _ => simp [keyDest] at hd
  | call sg tg as rs => exact (hcall sg tg as rs rfl).elim
  | _ => simp [keyDest] at hd

/-- **`res` holds vacuously**: result destinations are register-coloured. -/
theorem keyDest_not_slot {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) {x : XInstruction} (hx : x ∈ b.instructions) {d : Nat}
    (hd : keyDest x = some d) : slotVar t d = false := by
  obtain ⟨-, -, -, a, a', hem⟩ := TraceConflicts.trace_final ht
  obtain ⟨slot, codeB, slot', -, hall, -⟩ :=
    ShapeProof.emitLTL_block hem (ShapeProof.trace_sources_unique ht) hb
  by_cases hc : ∃ sg tg as rs, x = .call sg tg as rs
  · obtain ⟨sg, tg, as, rs, rfl⟩ := hc
    have hfix := CallSitesProof.callSites cfg context f t ht b
      (Array.mem_toList_iff.2 (Array.mem_of_getElem? hb)) _ hx
    obtain ⟨⟨m, -, rfl⟩, -⟩ := hfix
    simp only [keyDest, Option.some.injEq] at hd; subst hd
    exact slotVar_of_reg (ShapeProof.machine_loc ht m)
  · obtain ⟨n, r, he⟩ := emitsAll_mem hall x hx
    obtain ⟨m, hm⟩ := emit_dest_reg he hd fun sg tg as rs e => hc ⟨sg, tg, as, rs, e⟩
    exact slotVar_of_reg hm

end CompCert4Lean.Allocator.KeyTypesFacts
