import CompCert4Lean.Prototype.Json
import CompCert4Lean.Allocator.Allocator
import CompCert4Lean.Prototype.RuntimeHelpers

namespace CompCert4Lean.Prototype

open CompCert4Lean
open Common.AST Common.Errors
open Backend Backend.Locations
open Foundation.Numbers.Rocq.Coq
open Lib.Maps

abbrev z := ZArith.BinInt.Z.of_nat


def cfg := Config.pinnedLinuxX86_64 false 0 false false false false false

def optimizedCfg := Config.pinnedLinuxX86_64 false 2 true true true true false

def selectionFor (configuration : Config.CompilerConfig) : Selection.SelectionOracle :=
  { compileSwitch := compileSwitch
    ifConversionHeuristic := ifConversion configuration.options.optimConstprop }

def selectionOracle : Selection.SelectionOracle := selectionFor cfg

/-- The completeness pipeline's selection oracle: switches with bounded jump
tables, and builtins called at a foreign signature selected as ordinary calls. -/
def selectionForComplete (configuration : Config.CompilerConfig) : Selection.SelectionOracle :=
  { compileSwitch := compileSwitchComplete
    ifConversionHeuristic := ifConversion configuration.options.optimConstprop
    builtinCastsAsCalls := true }

def inlineCfg : Inlining.InliningConfig :=
  { enabled := false, functionsCalledOnce := false,
    inlineStatus := fun _ => .noinline, isStatic := fun _ => false }

def enumeration : Linearize.EnumerationService := enumerateBlocks

end CompCert4Lean.Prototype
