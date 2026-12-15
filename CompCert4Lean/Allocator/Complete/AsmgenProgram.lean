import CompCert4Lean.Allocator.Complete.AsmgenPipeline
import CompCert4Lean.Allocator.Complete.AsmgenDebugvar
import CompCert4Lean.Driver.Compiler
import CompCert4Lean.Allocator.Complete.BridgeCompat

/-!
# Asmgen acceptance for whole programs

Lifts `asmgen_accepts` from one function to a program: if every internal
function of the allocator's LTL program meets the per-function hypotheses,
the passes from Tunneling to Asmgen accept the program. `downstreamProgram`
is the tail of `Compiler.transf_rtl_program` after register allocation, with
its identity wrappers (`time`, `print`) removed.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenReady

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors

/-! ## Generic program transformations -/

/-- `f` is an internal function of `p`. -/
def InternalIn {F V : Type} (p : program (fundef F) V) (f : F) : Prop :=
  ∃ id, (id, globdef.Gfun (fundef.Internal f)) ∈ p.prog_defs

theorem transform_program_internal {F G V : Type} (t : F → G) (p : program (fundef F) V) (g : G)
    (h : InternalIn (transform_program (transf_fundef t) p) g) :
    ∃ f, InternalIn p f ∧ g = t f := by
  obtain ⟨id, hm⟩ := h
  simp only [transform_program, List.mem_map] at hm
  obtain ⟨⟨id', d⟩, hd, he⟩ := hm
  cases d with
  | Gfun fd =>
      cases fd with
      | Internal f =>
          simp only [transform_program_globdef, transf_fundef, Prod.mk.injEq, globdef.Gfun.injEq,
            fundef.Internal.injEq] at he
          exact ⟨f, ⟨id', hd⟩, he.2.symm⟩
      | External ef => simp [transform_program_globdef, transf_fundef] at he
  | Gvar v => simp [transform_program_globdef] at he

theorem transf_globdefs_ok {F G V : Type} (t : F → res G) (Q : F → Prop)
    (hQ : ∀ f, Q f → Succeeds (t f)) :
    ∀ (defs : List (ident × globdef (fundef F) V)),
      (∀ id f, (id, globdef.Gfun (fundef.Internal f)) ∈ defs → Q f) →
      ∃ defs', transf_globdefs (fun _ fd => transf_partial_fundef t fd)
          (fun _ v => (.OK v : res V)) defs = .OK defs' ∧
        ∀ id g, (id, globdef.Gfun (fundef.Internal g)) ∈ defs' →
          ∃ f, (id, globdef.Gfun (fundef.Internal f)) ∈ defs ∧ t f = .OK g
  | [], _ => ⟨[], rfl, fun _ _ h => nomatch h⟩
  | (id, d) :: rest, hdefs => by
      obtain ⟨tail, htail, hmem⟩ := transf_globdefs_ok t Q hQ rest
        (fun id f h => hdefs id f (List.mem_cons_of_mem _ h))
      cases d with
      | Gvar v =>
          refine ⟨(id, globdef.Gvar v) :: tail, ?_, ?_⟩
          · simp only [transf_globdefs, transf_globvar, htail]
          · intro id' g hg
            cases hg with
            | tail _ hg =>
                obtain ⟨f, hf, ht⟩ := hmem id' g hg
                exact ⟨f, List.mem_cons_of_mem _ hf, ht⟩
      | Gfun fd =>
          cases fd with
          | External ef =>
              refine ⟨(id, globdef.Gfun (fundef.External ef)) :: tail, ?_, ?_⟩
              · simp only [transf_partial_fundef] at htail
                simp only [transf_globdefs, transf_partial_fundef, htail]
              · intro id' g hg
                cases hg with
                | tail _ hg =>
                    obtain ⟨f, hf, ht⟩ := hmem id' g hg
                    exact ⟨f, List.mem_cons_of_mem _ hf, ht⟩
          | Internal f =>
              obtain ⟨g, hg⟩ := hQ f (hdefs id f List.mem_cons_self)
              refine ⟨(id, globdef.Gfun (fundef.Internal g)) :: tail, ?_, ?_⟩
              · simp only [transf_partial_fundef] at htail
                simp only [transf_globdefs, transf_partial_fundef, hg, htail]
              · intro id' g' hg'
                cases hg' with
                | head =>
                    exact ⟨f, List.mem_cons_self, hg⟩
                | tail _ hg' =>
                    obtain ⟨f', hf, ht⟩ := hmem id' g' hg'
                    exact ⟨f', List.mem_cons_of_mem _ hf, ht⟩

/-- A partial program transformation succeeds when it succeeds on every
internal function; each internal function of the result is the image of one
of the source. -/
theorem transform_partial_ok {F G V : Type} (t : F → res G) (Q : F → Prop)
    (hQ : ∀ f, Q f → Succeeds (t f)) (p : program (fundef F) V)
    (hp : ∀ f, InternalIn p f → Q f) :
    ∃ p', transform_partial_program (transf_partial_fundef t) p = .OK p' ∧
      ∀ g, InternalIn p' g → ∃ f, InternalIn p f ∧ t f = .OK g := by
  obtain ⟨defs, hdefs, hmem⟩ := transf_globdefs_ok (V := V) t Q hQ p.prog_defs
    (fun id f h => hp f ⟨id, h⟩)
  refine ⟨{ prog_defs := defs, prog_public := p.prog_public, prog_main := p.prog_main }, ?_, ?_⟩
  · simp only [transform_partial_program, transform_partial_program2, hdefs]
  · rintro g ⟨id, hg⟩
    obtain ⟨f, hf, ht⟩ := hmem id g hg
    exact ⟨f, ⟨id, hf⟩, ht⟩

/-! ## The downstream pipeline on programs -/

/-- The passes after register allocation, as `Compiler.transf_rtl_program`
runs them. -/
def downstreamProgram (cfg : Cfg) (service : CompCert4Lean.Backend.Linearize.EnumerationService)
    (p : CompCert4Lean.Backend.LTL.program) : res CompCert4Lean.X86.Asm.program :=
  match CompCert4Lean.Backend.Linearize.transf_program true service
      (CompCert4Lean.Backend.Tunneling.tunnel_program p) with
  | .Error e => .Error e
  | .OK p2 =>
      let p3 := CompCert4Lean.Backend.CleanupLabels.transf_program p2
      match (if CompCert4Lean.Driver.Compopts.debug cfg then
          CompCert4Lean.Backend.Debugvar.transf_program true cfg p3 else .OK p3) with
      | .Error e => .Error e
      | .OK p4 =>
          match CompCert4Lean.Backend.Stacking.transf_program cfg p4 with
          | .Error e => .Error e
          | .OK p5 => CompCert4Lean.X86.Asmgen.transf_program p5

/-- The per-function hypotheses of `asmgen_accepts`. -/
def FunctionHyps (cfg : Cfg) (service : CompCert4Lean.Backend.Linearize.EnumerationService)
    (f : LTLFunction) : Prop :=
  AsmgenReady cfg f = true ∧
  Succeeds (CompCert4Lean.Backend.Linearize.enumerate true service
    (CompCert4Lean.Backend.Tunneling.tunnel_function f)) ∧
  (∀ lf', ReachesStacking cfg service f lf' → FrameFits cfg lf') ∧
  (∀ lf' mf, ReachesStacking cfg service f lf' →
    CompCert4Lean.Backend.Stacking.transf_function cfg lf' = .OK mf → CodeFits mf)

theorem reaches_allLin (cfg : Cfg) (service) (f : LTLFunction) (h : FunctionHyps cfg service f)
    (lf' : LinearFunction) (hr : ReachesStacking cfg service f lf') :
    AllLin cfg lf'.fn_sig lf'.fn_code := by
  obtain ⟨hready, henum, _, _⟩ := h
  obtain ⟨lf, hlf, hd⟩ := hr
  obtain ⟨lf0, hlf0, _, hall⟩ := linearOf_ok cfg service f hready henum
  have heq : lf0 = lf := by rw [hlf0] at hlf; cases hlf; rfl
  subst heq
  unfold debugStage at hd
  cases hdb : CompCert4Lean.Driver.Compopts.debug cfg
  · rw [hdb] at hd
    cases hd
    exact hall
  · rw [hdb] at hd
    obtain ⟨lf'', hdv, _, hall''⟩ := debugvar_always_preserves cfg lf0 hall
    simp only [ite_true] at hd
    rw [hdv] at hd
    cases hd
    exact hall''

/-- **Asmgen acceptance for programs.** If every internal function of the
allocator's LTL program meets `FunctionHyps`, every pass from Tunneling to
Asmgen accepts the program. -/
theorem asmgen_accepts_program (cfg : Cfg) (service) (p : CompCert4Lean.Backend.LTL.program)
    (hp : ∀ f, InternalIn p f → FunctionHyps cfg service f) :
    Succeeds (downstreamProgram cfg service p) := by
  -- Tunneling and Linearize
  have h1 : ∀ g, InternalIn (CompCert4Lean.Backend.Tunneling.tunnel_program p) g →
      ∃ f, FunctionHyps cfg service f ∧ g = CompCert4Lean.Backend.Tunneling.tunnel_function f := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := transform_program_internal _ p g hg
    exact ⟨f, hp f hf, rfl⟩
  obtain ⟨p2, hp2, hmem2⟩ := transform_partial_ok
    (CompCert4Lean.Backend.Linearize.transf_function true service)
    (fun g => ∃ f, FunctionHyps cfg service f ∧ g = CompCert4Lean.Backend.Tunneling.tunnel_function f)
    (by
      rintro g ⟨f, hf, rfl⟩
      obtain ⟨enum, he⟩ := hf.2.1
      exact ⟨_, by unfold CompCert4Lean.Backend.Linearize.transf_function; rw [he]⟩)
    _ h1
  -- CleanupLabels: each internal function is `linearOf` of a source function
  have h3 : ∀ g, InternalIn (CompCert4Lean.Backend.CleanupLabels.transf_program p2) g →
      ∃ f, FunctionHyps cfg service f ∧ linearOf service f = .OK g := by
    intro g hg
    obtain ⟨g2, hg2, rfl⟩ := transform_program_internal _ p2 g hg
    obtain ⟨g1, hg1, hlin⟩ := hmem2 g2 hg2
    obtain ⟨f, hf, rfl⟩ := h1 g1 hg1
    exact ⟨f, hf, by unfold linearOf; rw [hlin]⟩
  -- Debugvar: each internal function reaches Stacking
  have h4 : ∃ p4, (if CompCert4Lean.Driver.Compopts.debug cfg then
        CompCert4Lean.Backend.Debugvar.transf_program true cfg
          (CompCert4Lean.Backend.CleanupLabels.transf_program p2)
      else .OK (CompCert4Lean.Backend.CleanupLabels.transf_program p2)) = .OK p4 ∧
      ∀ g, InternalIn p4 g → ∃ f, FunctionHyps cfg service f ∧ ReachesStacking cfg service f g := by
    cases hdb : CompCert4Lean.Driver.Compopts.debug cfg
    · refine ⟨_, rfl, fun g hg => ?_⟩
      obtain ⟨f, hf, hl⟩ := h3 g hg
      exact ⟨f, hf, g, hl, by simp [debugStage, hdb]⟩
    · obtain ⟨p4, hp4, hmem4⟩ := transform_partial_ok
        (CompCert4Lean.Backend.Debugvar.transf_function true cfg)
        (fun g => ∃ f, FunctionHyps cfg service f ∧ linearOf service f = .OK g)
        (by
          rintro g ⟨f, hf, hl⟩
          obtain ⟨lf0, hlf0, _, hall⟩ := linearOf_ok cfg service f hf.1 hf.2.1
          have heq : lf0 = g := by rw [hlf0] at hl; cases hl; rfl
          subst heq
          obtain ⟨lf', hdv, _⟩ := debugvar_always_preserves cfg lf0 hall
          exact ⟨lf', hdv⟩)
        _ h3
      refine ⟨p4, ?_, fun g hg => ?_⟩
      · simp only [ite_true]
        exact hp4
      · obtain ⟨g3, hg3, hdv⟩ := hmem4 g hg
        obtain ⟨f, hf, hl⟩ := h3 g3 hg3
        exact ⟨f, hf, g3, hl, by simp [debugStage, hdb, hdv]⟩
  obtain ⟨p4, hp4, hmem4⟩ := h4
  -- Stacking
  obtain ⟨p5, hp5, hmem5⟩ := transform_partial_ok
    (CompCert4Lean.Backend.Stacking.transf_function cfg)
    (fun g => ∃ f, FunctionHyps cfg service f ∧ ReachesStacking cfg service f g)
    (by
      rintro g ⟨f, hf, hr⟩
      obtain ⟨mf, hmf, _⟩ := stacking_asmgen_ok cfg g (reaches_allLin cfg service f hf g hr)
        (hf.2.2.1 g hr) (hf.2.2.2 g · hr)
      exact ⟨mf, hmf⟩)
    p4 hmem4
  -- Asmgen
  obtain ⟨p6, hp6, _⟩ := transform_partial_ok
    CompCert4Lean.X86.Asmgen.transf_function
    (fun mf => ∃ g f, FunctionHyps cfg service f ∧ ReachesStacking cfg service f g ∧
      CompCert4Lean.Backend.Stacking.transf_function cfg g = .OK mf)
    (by
      rintro mf ⟨g, f, hf, hr, hmf⟩
      obtain ⟨mf', hmf', hasm⟩ := stacking_asmgen_ok cfg g (reaches_allLin cfg service f hf g hr)
        (hf.2.2.1 g hr) (hf.2.2.2 g · hr)
      have heq : mf' = mf := by rw [hmf'] at hmf; cases hmf; rfl
      subst heq
      exact hasm)
    p5
    (by
      intro mf hm
      obtain ⟨g, hg, hmf⟩ := hmem5 mf hm
      obtain ⟨f, hf, hr⟩ := hmem4 g hg
      exact ⟨g, f, hf, hr, hmf⟩)
  refine ⟨p6, ?_⟩
  unfold downstreamProgram
  rw [show CompCert4Lean.Backend.Linearize.transf_program true service
      (CompCert4Lean.Backend.Tunneling.tunnel_program p) = .OK p2 from hp2]
  simp only []
  rw [hp4]
  simp only []
  rw [show CompCert4Lean.Backend.Stacking.transf_program cfg p4 = .OK p5 from hp5]
  exact hp6

end CompCert4Lean.Allocator.Complete.AsmgenReady

namespace CompCert4Lean.Allocator.Complete.AsmgenReady
open CompCert4Lean.Driver.Compiler CompCert4Lean.Backend CompCert4Lean.Common.Errors

/-- `downstreamProgram` is the tail of `Compiler.transf_rtl_program` after
register allocation (stage names are irrelevant: `time` ignores them). -/
theorem compiler_tail (cfg : CompCert4Lean.Config.CompilerConfig) (service : Linearize.EnumerationService)
    (p18 : CompCert4Lean.Common.Errors.res LTL.program)
    (n1 n2 n3 n4 n5 n6 : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string) :
    (let p19 := apply_total _ _ p18 (print print_LTL)
     let p20 := apply_total _ _ p19 (time n1 Tunneling.tunnel_program)
     let p21 := apply_partial _ _ p20
       (time n2 (Linearize.transf_program true service))
     let p22 := apply_total _ _ p21 (time n3 CleanupLabels.transf_program)
     let p23 := apply_partial _ _ p22
       (partial_if (fun _ => Driver.Compopts.debug cfg)
         (time n4 (Debugvar.transf_program true cfg)))
     let p24 := apply_partial _ _ p23 (time n5 (Stacking.transf_program cfg))
     let p25 := apply_total _ _ p24 (print print_Mach)
     apply_partial _ _ p25 (time n6 X86.Asmgen.transf_program)) =
    apply_partial _ _ p18 (downstreamProgram cfg service) := by
  cases p18 with
  | Error e => rfl
  | OK p =>
      simp only [apply_total, apply_partial, print, time, partial_if,
        downstreamProgram]
      cases Linearize.transf_program true service (Tunneling.tunnel_program p) with
      | Error e => rfl
      | OK p2 =>
          simp only []
          cases (if Driver.Compopts.debug cfg = true then
              Debugvar.transf_program true cfg (CleanupLabels.transf_program p2)
            else OK (CleanupLabels.transf_program p2)) with
          | Error e => rfl
          | OK p4 =>
              simp only []
              cases Stacking.transf_program cfg p4 <;> rfl

end CompCert4Lean.Allocator.Complete.AsmgenReady

namespace CompCert4Lean.Allocator.Complete.AsmgenReady

/-- Hypothesis for the bridge: its pre-expansion builtin check accepts the
Asm program the downstream passes produce. -/
def BridgeAccepts (cfg : Cfg) (service : CompCert4Lean.Backend.Linearize.EnumerationService)
    (p : CompCert4Lean.Backend.LTL.program) : Prop :=
  ∀ asm, downstreamProgram cfg service p = .OK asm →
    BridgeCompat.asmProgramCompatible asm = true

/-- Everything from Tunneling to the bridge's builtin check accepts the
allocator's program. -/
theorem pipeline_accepts_program (cfg : Cfg) (service) (p : CompCert4Lean.Backend.LTL.program)
    (hp : ∀ f, InternalIn p f → FunctionHyps cfg service f) (hbridge : BridgeAccepts cfg service p) :
    ∃ asm, downstreamProgram cfg service p = .OK asm ∧
      BridgeCompat.asmProgramCompatible asm = true := by
  obtain ⟨asm, h⟩ := asmgen_accepts_program cfg service p hp
  exact ⟨asm, h, hbridge asm h⟩

end CompCert4Lean.Allocator.Complete.AsmgenReady
