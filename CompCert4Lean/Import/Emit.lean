import CompCert4Lean.Import.Program
import CompCert4Lean.Prototype.Codecs

/-!
# The Csyntax interchange file

The translator writes the file the OCaml bridge writes after its frontend
(`bridge/bridge.ml`, `source_json`), so that `leanCompiler` and the bridge's
assembly printer (`print_named`) read it unchanged.
-/

namespace CompCert4Lean.Import

open Lean
open CompCert4Lean.Prototype

def formatVersion := "compcert4lean-prototype-v3"
def codecFuel := 16777216

/-- The configuration the driver passes (`bridge.ml`, `configure`). -/
structure Configuration where
  pic : Bool := false
  common : Bool := false
  optimization : String := "O0"

def posJson (n : Nat) : Json := .str (toString n)

def identJson (x : Ident) : Json := posJson (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.to_nat x)

def initKindJson (s : String) : Json := .str s

def sectionJson : Section → Json
  | .text => node "text" []
  | .data i => node "data" [initKindJson i]
  | .smallData i => node "small_data" [initKindJson i]
  | .const i => node "const" [initKindJson i]
  | .smallConst i => node "small_const" [initKindJson i]
  | .string n => node "string" [posJson n]
  | .literal n => node "literal" [posJson n]
  | .jumptable => node "jumptable" []
  | .user n w x => node "user" [.str n, .bool w, .bool x]

def declJson (d : DeclInfo) : Json :=
  Json.mkObj [("storage", .str d.storage), ("defined", .bool d.defined),
    ("size", match d.size with | some n => .str (toString n) | none => .null),
    ("alignment", match d.alignment with | some n => .str (toString n) | none => .null),
    ("sections", .arr (d.sections.map sectionJson).toArray),
    ("access", .str d.access), ("inline", .str d.inline)]

def sortDedup (xs : Array String) : Array String :=
  xs.qsort (· < ·) |>.foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]

def outputJson (cfg : Configuration) (o : Output) : Except String Json := do
  let declsBy : Std.HashMap Nat DeclInfo :=
    o.decls.foldl (fun m (x, d) => m.insert (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.to_nat x) d) {}
  let functions := o.defs.filterMap fun (x, g) => match g with
    | .Gfun _ =>
        let d := declsBy.get? (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.to_nat x)
        some (Json.arr #[identJson x, Json.mkObj [("inline", .str ((d.map (·.inline)).getD "none")),
          ("static", .bool ((d.map (·.storage == "static")).getD false))]])
    | .Gvar _ => none
  let sortedDecls := o.decls.qsort fun a b =>
    Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.to_nat a.1 < Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.to_nat b.1
  let symbols := sortedDecls.map fun (x, d) =>
    Json.arr #[identJson x, Json.mkObj [("storage", .str d.storage), ("definedHere", .bool d.defined),
      ("size", match d.size with | some n => .str (toString n) | none => .null)]]
  let configuration := Json.mkObj [("pic", .bool cfg.pic), ("pie", .bool false), ("common", .bool cfg.common),
    ("optimization", .str cfg.optimization), ("functions", .arr functions.toArray), ("symbols", .arr symbols)]
  let defs ← o.defs.mapM fun (x, g) => do
    return Json.arr #[identJson x, ← enc_CGlobdef codecFuel g]
  let composites ← o.composites.mapM (enc_Ctypes_composite_definition codecFuel)
  return Json.mkObj [
    ("format", .str formatVersion),
    ("target", .str s!"x86_64-linux-sysv-{cfg.optimization}"),
    ("configuration", configuration),
    ("allocationContext", Json.mkObj [("reserved", .arr ((sortDedup o.reserved).map Json.str))]),
    ("fresh", posJson o.fresh),
    ("definitions", .arr defs.toArray),
    ("public", .arr (o.publics.map identJson).toArray),
    ("main", identJson o.main),
    ("composites", .arr composites.toArray),
    ("names", .arr (o.names.map fun (n, s) => Json.arr #[posJson n, .str s])),
    ("declarations", .arr (sortedDecls.map fun (x, d) => Json.arr #[identJson x, declJson d]))]

end CompCert4Lean.Import
