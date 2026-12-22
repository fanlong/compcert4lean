/-
SPDX-License-Identifier: MIT

Differential test: CompCert4Lean's `Lib/Floats` against lean-hardware-float's
`X86Float.F64` / `X86Float.F32` (on the value types `IEEEFloat.F64` / `F32`),
compared on raw bits.

`Lib/Floats` defines its operations as the library's, so this checks the
wiring: operand order, the comparison and integer-conversion mappings, and the
`Integers` round trips.

Run with `lake exe floatDiff [permille]`.  `permille` (default 1000) scales
every random sample size, in thousandths of the full run (1M cases per binary
op); `0` runs the edge values and their pairs only.  CI runs 100.
-/
import CompCert4Lean.Lib.Floats
import CompCert4Lean.X86.Builtins1
-- Not used by the test; imported so `lake build floatDiff` checks the proved
-- counterpart of the builtin mapping below.
import CompCert4Lean.Lib.FloatsBridgeBuiltins
import X86Float

namespace FloatDiff

open CompCert4Lean
open CompCert4Lean.Lib.Integers (comparison)

abbrev CF64 := CompCert4Lean.Lib.Floats.float
abbrev CF32 := CompCert4Lean.Lib.Floats.float32

/-! ## Semantic mapping

Every pair below is compared on raw bits (or on `Option` of raw integer bits).

* NaN policy.  CompCert's x86-64 `Archi` (`X86_64/Archi.lean`) sets
  `choose_nan_64/32` to "the first NaN operand in the list", builds the list
  in operand order (`binop_nan x y` = `cons_pl x (cons_pl y [])`), and always
  quiets it (`quiet_nan_64` sets the quiet bit, keeps sign and payload).  The
  default NaN is `(sign = true, payload = 2^51 / 2^22)`, i.e. `0xFFF8000000000000`
  / `0xFFC00000`.  lean-hardware-float's `x86Policy` uses `NaN.propagate`, the
  first NaN operand in operand order, quieted, and `NaN.default`, sign 1 with
  only the quiet bit.  `F64.add a b` is `addsd` with `a` in the destination,
  so CompCert's `Float.add x y` maps to `F64.add x y` with no swap.  This is
  Intel SDM Vol. 1 Table 4-7 for SSE: the first source operand wins,
  quieted.
* `float_of_single_preserves_sNaN = false` and `float_conversion_default_nan
  = false`: single↔double conversion of a NaN keeps sign, quiets, and shifts
  the payload by 29 bits (left on widening, right on narrowing).  This is
  `cvtss2sd` / `cvtsd2ss`, and the library's `NaN.convert`.
* `Float.of_single` ↔ `F32.toF64`; `Float.to_single` ↔ `F64.toF32`.
  (`Float32.to_double` / `of_double` are these same functions.)
* Arithmetic `add sub mul div sqrt` ↔ library `add sub mul div sqrt`
  (round to nearest even, flags discarded).  `neg`/`abs` ↔ `neg`/`abs`
  (pure sign-bit operations on both sides, NaNs included).
* Comparisons.  CompCert's `cmp c x y` is `cmp_of_comparison c (compare x y)`
  with `compare = none` for unordered.  So
  `Ceq ↔ eq x y`, `Cne ↔ !eq x y` (true when unordered),
  `Clt ↔ lt x y`, `Cle ↔ le x y`, `Cgt ↔ lt y x`, `Cge ↔ le y x`
  (all false when unordered), and `compare` ↔ the four-way `cmp`, with
  `none ↔ .unordered`.  The library's `lt`/`le` are the *signalling*
  predicates, but only their Boolean result is compared, and that is the
  same for the quiet and signalling forms.
  `ordered x y` ↔ `!unordered x y`.
* `of_int/of_intu/of_long/of_longu` ↔ `ofInt32/ofUInt32/ofInt64/ofUInt64`
  (one rounding, nearest even), on the same bit pattern.
* `to_int/to_intu/to_long/to_longu` (truncation with the C range of the
  target type, `none` outside) ↔ `toInt32?/toUInt32?/toInt64?/
  toUInt64?` (truncation, `none` for NaN, infinities and out of range).
  The C behaviour outside the range is undefined (C11 6.3.1.4p1), and both
  sides return `none` there, so no case is excluded.
* x86 `__builtin_fmax` / `__builtin_fmin` (`X86/Builtins1.lean`, `float`
  only), defined as `if compare x y = Gt then x else y` (and `Lt` for
  `fmin`) ↔ `F64.max x y` / `F64.min x y`, which are `maxsd` / `minsd` with
  `x` in the destination: the second operand is returned when the operands
  are equal or unordered (SDM Vol. 2, MAXSD/MINSD).
* No counterpart: CompCert's `Floats` has no `fma`, `min` or `max`
  (`Archi.fma_order` exists, but there is no `Float.fma`); `exact_inverse`
  and `to_bits`/`of_bits` have no library operation.
-/

/-! ## Random numbers (splitmix64) -/

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.s + 0x9E3779B97F4A7C15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-! ## Value classes, for grouping mismatches -/

def cls64 (b : BitVec 64) : String :=
  let s := if b.getMsbD 0 then "-" else "+"
  let e := (b >>> 52).toNat % 2048
  let m := b.toNat % 2 ^ 52
  s ++ (if e == 0 then (if m == 0 then "0" else "sub")
    else if e == 2047 then (if m == 0 then "inf" else if m ≥ 2 ^ 51 then "qnan" else "snan")
    else "norm")

def cls32 (b : BitVec 32) : String :=
  let s := if b.getMsbD 0 then "-" else "+"
  let e := (b >>> 23).toNat % 256
  let m := b.toNat % 2 ^ 23
  s ++ (if e == 0 then (if m == 0 then "0" else "sub")
    else if e == 255 then (if m == 0 then "inf" else if m ≥ 2 ^ 22 then "qnan" else "snan")
    else "norm")

def hexN (w : Nat) (n : Nat) : String :=
  let d := (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (w - d.length) '0' ++ d)

def hex64 (b : BitVec 64) : String := hexN 16 b.toNat
def hex32 (b : BitVec 32) : String := hexN 8 b.toNat

def optHex (w : Nat) : Option Nat → String
  | none => "none"
  | some n => hexN w n

def optCls (w : Nat) : Option Nat → String
  | none => "none"
  | some n => if n == 0 then "0" else if n.testBit (w * 4 - 1) then "msb" else "some"

/-! ## Statistics -/

structure MClass where
  key : String
  count : Nat
  sample : String

structure OpStats where
  name : String
  cases : Nat := 0
  mismatches : Nat := 0
  classes : Array MClass := #[]
  millis : Nat := 0

def OpStats.record (st : OpStats) (ok : Bool) (key : Unit → String)
    (ex : Unit → String) : OpStats :=
  let st := { st with cases := st.cases + 1 }
  if ok then st else
  let k := key ()
  let st := { st with mismatches := st.mismatches + 1 }
  match st.classes.findIdx? (·.key == k) with
  | some i => { st with classes := st.classes.modify i fun c => { c with count := c.count + 1 } }
  | none => { st with classes := st.classes.push ⟨k, 1, ex ()⟩ }

/-! ## Edge values -/

def withSigns64 (l : List Nat) : Array (BitVec 64) :=
  (l.flatMap fun n => [BitVec.ofNat 64 n, BitVec.ofNat 64 (n + 2 ^ 63)]).toArray

def withSigns32 (l : List Nat) : Array (BitVec 32) :=
  (l.flatMap fun n => [BitVec.ofNat 32 n, BitVec.ofNat 32 (n + 2 ^ 31)]).toArray

/-- Positive encodings `k-2 .. k+2` around the encoding of `2^e` (`k = bits(2^e)`). -/
def around64 (e : Nat) : List Nat :=
  let k := (1023 + e) * 2 ^ 52
  [k - 2, k - 1, k, k + 1, k + 2]

def around32 (e : Nat) : List Nat :=
  let k := (127 + e) * 2 ^ 23
  [k - 2, k - 1, k, k + 1, k + 2]

/-- binary64 edge values (both signs of each). -/
def edges64 : Array (BitVec 64) := withSigns64 <|
  [ 0, 1, 2, 0x000FFFFFFFFFFFFF, 0x0008000000000000,           -- zero, subnormals
    0x0010000000000000, 0x0010000000000001,                    -- smallest normals
    0x7FEFFFFFFFFFFFFF, 0x7FEFFFFFFFFFFFFE,                    -- largest normals
    0x3FE0000000000000, 0x3FE0000000000001, 0x3FEFFFFFFFFFFFFF, -- 0.5, below 1
    0x4008000000000000, 0x3FF8000000000000, 0x3FD5555555555555, -- 3, 1.5, 1/3
    0x7FF0000000000000,                                        -- infinity
    0x7FF8000000000000, 0x7FF8000000000001, 0x7FFFFFFFFFFFFFFF, -- quiet NaNs
    0x7FFC00000000BEEF, 0x7FF8000020000000,
    0x7FF0000000000001, 0x7FF4000000000000, 0x7FF7FFFFFFFFFFFF, -- signalling NaNs
    0x7FF0000020000000, 0x7FF000001FFFFFFF, 0x7FF00000DEAD0000,
    -- binary32 boundaries, seen as binary64
    0x47EFFFFFE0000000, 0x47EFFFFFEFFFFFFF, 0x47EFFFFFF0000000, 0x47F0000000000000, -- FLT_MAX region
    0x3810000000000000, 0x380FFFFFFFFFFFFF, 0x380FFFFFF0000000, -- FLT_MIN region
    0x36A0000000000000, 0x3690000000000000, 0x3690000000000001, 0x368FFFFFFFFFFFFF, -- FLT_TRUE_MIN, half
    0x3FF0000010000000, 0x3FF0000030000000, 0x3FF0000010000001 ] -- 1 + half-ulp(f32) ties
  ++ ([0, 1, 23, 24, 31, 32, 52, 53, 63, 64].flatMap around64)

def edges32 : Array (BitVec 32) := withSigns32 <|
  [ 0, 1, 2, 0x007FFFFF, 0x00400000, 0x00800000, 0x00800001,
    0x7F7FFFFF, 0x7F7FFFFE, 0x3F000000, 0x3F000001, 0x3F7FFFFF,
    0x40400000, 0x3FC00000, 0x3EAAAAAB,
    0x7F800000,
    0x7FC00000, 0x7FC00001, 0x7FFFFFFF, 0x7FE0BEEF,
    0x7F800001, 0x7FA00000, 0x7FBFFFFF, 0x7F80DEAD ]
  ++ ([0, 1, 23, 24, 31, 32, 63, 64].flatMap around32)

def intEdges32 : Array (BitVec 32) :=
  ([0, 1, 2, 3, 0x7FFFFFFF, 0x7FFFFFFE, 0x80000000, 0x80000001, 0xFFFFFFFF,
    0xFFFFFFFE, 0x00FFFFFF, 0x01000000, 0x01000001, 0x01000003, 0xFEFFFFFF,
    0xFF000000, 0xFF000001, 0x7FFFFFC0, 0x7FFFFF80, 0x7FFFFF7F, 0xFFFFFF80,
    0xFFFFFF7F, 0x12345678] : List Nat).toArray.map (BitVec.ofNat 32)

def intEdges64 : Array (BitVec 64) :=
  let base : List Int := [0, 1, 2, 3, -1, -2, 2^24 - 1, 2^24, 2^24 + 1, 2^24 + 3,
    2^31 - 1, 2^31, 2^31 + 1, -(2^31), -(2^31) - 1, 2^32 - 1, 2^32, 2^32 + 1,
    2^53 - 1, 2^53, 2^53 + 1, 2^53 + 2, 2^53 + 3, -(2^53) - 1,
    2^63 - 1, 2^63 - 2^10, 2^63 - 2^10 - 1, 2^63 - 2^9, 2^63 - 2^39, 2^63 - 2^39 - 1,
    -(2^63), -(2^63) + 1, 2^64 - 1, 2^64 - 2^11, 2^64 - 2^11 - 1, 2^64 - 2^10,
    2^64 - 2^40, 2^64 - 2^40 - 1, 0x0123456789ABCDEF]
  base.toArray.map (BitVec.ofInt 64)

/-! ## Random generators -/

/-- A random binary64 bit pattern: uniform bits half the time, otherwise a
random sign and mantissa with an exponent near an edge, near the bias, or in
the integer-conversion range. -/
def rand64 (g : Rng) : BitVec 64 × Rng :=
  let (a, g) := g.next
  let (b, g) := g.next
  let mode := a % 16
  if mode < 8 then (BitVec.ofNat 64 b.toNat, g) else
  let sign := (a >>> 4) % 2
  let mant : UInt64 := match (a >>> 5) % 4 with
    | 0 => b % ((1 : UInt64) <<< 52)
    | 1 => (b % ((1 : UInt64) <<< 52)) >>> ((a >>> 7) % 52) <<< ((a >>> 7) % 52) -- low bits clear
    | 2 => (1 : UInt64) <<< ((b >>> 8) % 52) ||| (b % 2)                                   -- sparse
    | _ => (((1 : UInt64) <<< 52) - 1) ^^^ (b % 8)                                          -- dense
  let r := (a >>> 16)
  let e : UInt64 := match mode with
    | 8 | 9 => r % 4                         -- zero / subnormal / smallest normals
    | 10 => 2047 - r % 4                     -- infinity / NaN / largest normals
    | 11 | 12 => 1023 - 64 + r % 129         -- values near 1 and the integer range
    | 13 => 1023 - 150 + r % 300             -- around binary32's range
    | 14 => 1023 + 127 - 4 + r % 8           -- binary32 overflow
    | _ => 1023 - 126 - 30 + r % 34          -- binary32 subnormals
  (BitVec.ofNat 64 ((sign <<< 63) ||| (e <<< 52) ||| mant).toNat, g)

def rand32 (g : Rng) : BitVec 32 × Rng :=
  let (a, g) := g.next
  let (b, g) := g.next
  let mode := a % 16
  if mode < 8 then (BitVec.ofNat 32 (b % ((1 : UInt64) <<< 32)).toNat, g) else
  let sign := (a >>> 4) % 2
  let mant : UInt64 := match (a >>> 5) % 4 with
    | 0 => b % ((1 : UInt64) <<< 23)
    | 1 => (b % ((1 : UInt64) <<< 23)) >>> ((a >>> 7) % 23) <<< ((a >>> 7) % 23)
    | 2 => (1 : UInt64) <<< ((b >>> 8) % 23) ||| (b % 2)
    | _ => (((1 : UInt64) <<< 23) - 1) ^^^ (b % 8)
  let r := (a >>> 16)
  let e : UInt64 := match mode with
    | 8 | 9 | 10 => r % 4
    | 11 | 12 => 255 - r % 4
    | _ => 127 - 64 + r % 129
  (BitVec.ofNat 32 ((sign <<< 31) ||| (e <<< 23) ||| mant).toNat, g)

/-- A second operand: one time in four, close in exponent to the first
(cancellation, rounding at the boundary), otherwise independent. -/
def near64 (x : BitVec 64) (g : Rng) : BitVec 64 × Rng :=
  let (a, g) := g.next
  if a % 4 != 0 then rand64 g else
  let (b, g) := g.next
  let e := ((x >>> 52).toNat % 2048 : Int) + ((a >>> 2) % 121).toNat - 60
  let e := (max 0 (min 2047 e)).toNat
  let s := if (a >>> 10) % 2 == 0 then 0 else 2 ^ 63
  let m := if (a >>> 11) % 2 == 0 then b.toNat % 2 ^ 52 else (x.toNat + b.toNat % 8) % 2 ^ 52
  (BitVec.ofNat 64 (s + e * 2 ^ 52 + m), g)

def near32 (x : BitVec 32) (g : Rng) : BitVec 32 × Rng :=
  let (a, g) := g.next
  if a % 4 != 0 then rand32 g else
  let (b, g) := g.next
  let e := ((x >>> 23).toNat % 256 : Int) + ((a >>> 2) % 61).toNat - 30
  let e := (max 0 (min 255 e)).toNat
  let s := if (a >>> 10) % 2 == 0 then 0 else 2 ^ 31
  let m := if (a >>> 11) % 2 == 0 then b.toNat % 2 ^ 23 else (x.toNat + b.toNat % 8) % 2 ^ 23
  (BitVec.ofNat 32 (s + e * 2 ^ 23 + m), g)

/-- A random 64-bit integer: uniform, of random bit length, or near a power of two. -/
def randInt (g : Rng) : BitVec 64 × Rng :=
  let (a, g) := g.next
  let (b, g) := g.next
  let v : UInt64 := match a % 4 with
    | 0 => b
    | 1 => b >>> ((a >>> 2) % 64)
    | 2 => ((1 : UInt64) <<< ((a >>> 2) % 64)) + (b % 64) - 32
    | _ => (0 : UInt64) - (b >>> ((a >>> 2) % 64))
  (BitVec.ofNat 64 v.toNat, g)

/-! ## Generic drivers

Each operation is split into parts (the edge cases, then chunks of the random
sample, each with its own seed), so that the parts can run in parallel. -/

abbrev Check := Bool × (Unit → String) × (Unit → String)

def chunk : Nat := 50000

def timed (act : IO OpStats) : IO OpStats := do
  let t0 ← IO.monoMsNow
  let st ← act
  let t1 ← IO.monoMsNow
  return { st with millis := t1 - t0 }

/-- The random-sample chunks of `n` cases. -/
def chunks (n : Nat) (seed : UInt64) : List (Nat × UInt64) :=
  (List.range ((n + chunk - 1) / chunk)).map fun i =>
    (min chunk (n - i * chunk), seed * 0x100000001B3 + i.toUInt64)

/-- Binary operation on `BitVec w`: all pairs of edges, then `n` random pairs. -/
def runBin {w : Nat} (name : String) (edges : Array (BitVec w))
    (gen : Rng → BitVec w × Rng) (near : BitVec w → Rng → BitVec w × Rng)
    (n : Nat) (seed : UInt64) (check : BitVec w → BitVec w → Check) :
    List (IO OpStats) :=
  let edgePart : IO OpStats := timed do
    let mut st : OpStats := { name }
    for x in edges do
      for y in edges do
        let (ok, key, ex) := check x y
        st := st.record ok key ex
    return st
  edgePart :: (chunks n seed).map fun (k, sd) => timed do
    let mut st : OpStats := { name }
    let mut g : Rng := ⟨sd⟩
    for _ in [0:k] do
      let (x, g1) := gen g
      let (y, g2) := near x g1
      g := g2
      let (ok, key, ex) := check x y
      st := st.record ok key ex
    return st

/-- Unary operation on `BitVec w`: every edge, then `n` random inputs. -/
def runUn {w : Nat} (name : String) (edges : Array (BitVec w))
    (gen : Rng → BitVec w × Rng) (n : Nat) (seed : UInt64)
    (check : BitVec w → Check) : List (IO OpStats) :=
  let edgePart : IO OpStats := timed do
    let mut st : OpStats := { name }
    for x in edges do
      let (ok, key, ex) := check x
      st := st.record ok key ex
    return st
  edgePart :: (chunks n seed).map fun (k, sd) => timed do
    let mut st : OpStats := { name }
    let mut g : Rng := ⟨sd⟩
    for _ in [0:k] do
      let (x, g1) := gen g
      g := g1
      let (ok, key, ex) := check x
      st := st.record ok key ex
    return st

/-- Merge the parts of one operation, keeping the first example of each class. -/
def OpStats.merge (a b : OpStats) : OpStats :=
  let classes := b.classes.foldl (init := a.classes) fun acc c =>
    match acc.findIdx? (·.key == c.key) with
    | some i => acc.modify i fun d => { d with count := d.count + c.count }
    | none => acc.push c
  { name := a.name, cases := a.cases + b.cases, mismatches := a.mismatches + b.mismatches,
    classes, millis := a.millis + b.millis }

/-! ## Checks -/

def bin64 (cc : CF64 → CF64 → CF64) (lib : BitVec 64 → BitVec 64 → BitVec 64)
    (x y : BitVec 64) : Bool × (Unit → String) × (Unit → String) :=
  let r := (cc ⟨x⟩ ⟨y⟩).bits
  let l := lib x y
  (r == l, fun _ => s!"{cls64 x},{cls64 y} -> cc {cls64 r} / lib {cls64 l}",
    fun _ => s!"x={hex64 x} y={hex64 y}: CompCert {hex64 r}, library {hex64 l}")

def bin32 (cc : CF32 → CF32 → CF32) (lib : BitVec 32 → BitVec 32 → BitVec 32)
    (x y : BitVec 32) : Bool × (Unit → String) × (Unit → String) :=
  let r := (cc ⟨x⟩ ⟨y⟩).bits
  let l := lib x y
  (r == l, fun _ => s!"{cls32 x},{cls32 y} -> cc {cls32 r} / lib {cls32 l}",
    fun _ => s!"x={hex32 x} y={hex32 y}: CompCert {hex32 r}, library {hex32 l}")

def un64 (cc : CF64 → CF64) (lib : BitVec 64 → BitVec 64) (x : BitVec 64) :
    Bool × (Unit → String) × (Unit → String) :=
  let r := (cc ⟨x⟩).bits
  let l := lib x
  (r == l, fun _ => s!"{cls64 x} -> cc {cls64 r} / lib {cls64 l}",
    fun _ => s!"x={hex64 x}: CompCert {hex64 r}, library {hex64 l}")

def un32 (cc : CF32 → CF32) (lib : BitVec 32 → BitVec 32) (x : BitVec 32) :
    Bool × (Unit → String) × (Unit → String) :=
  let r := (cc ⟨x⟩).bits
  let l := lib x
  (r == l, fun _ => s!"{cls32 x} -> cc {cls32 r} / lib {cls32 l}",
    fun _ => s!"x={hex32 x}: CompCert {hex32 r}, library {hex32 l}")

def boolCheck {w : Nat} (cls : BitVec w → String) (hex : BitVec w → String)
    (cc lib : Bool) (x y : BitVec w) : Bool × (Unit → String) × (Unit → String) :=
  (cc == lib, fun _ => s!"{cls x},{cls y} -> cc {cc} / lib {lib}",
    fun _ => s!"x={hex x} y={hex y}: CompCert {cc}, library {lib}")

def cmpName : comparison → String
  | .Ceq => "Ceq" | .Cne => "Cne" | .Clt => "Clt" | .Cle => "Cle" | .Cgt => "Cgt" | .Cge => "Cge"

/-- The library side of `cmp c x y`. -/
def libCmp {w : Nat} (eq lt le : BitVec w → BitVec w → Bool) (c : comparison)
    (x y : BitVec w) : Bool :=
  match c with
  | .Ceq => eq x y
  | .Cne => !eq x y
  | .Clt => lt x y
  | .Cle => le x y
  | .Cgt => lt y x
  | .Cge => le y x

def rcmpName : Option Foundation.Numbers.Rocq.Coq.comparison → String
  | none => "none" | some .Lt => "Lt" | some .Eq => "Eq" | some .Gt => "Gt"

def specCmpName : IEEEFloat.Spec.Cmp → String
  | .lt => "Lt" | .eq => "Eq" | .gt => "Gt" | .unordered => "none"

def compareCheck {w : Nat} (cls : BitVec w → String) (hex : BitVec w → String)
    (cc : Option Foundation.Numbers.Rocq.Coq.comparison) (lib : IEEEFloat.Spec.Cmp)
    (x y : BitVec w) : Bool × (Unit → String) × (Unit → String) :=
  let a := rcmpName cc
  let b := specCmpName lib
  (a == b, fun _ => s!"{cls x},{cls y} -> cc {a} / lib {b}",
    fun _ => s!"x={hex x} y={hex y}: CompCert {a}, library {b}")

/-- Integer → float: `n` is the 64-bit pattern; 32-bit ops use its low half. -/
def intToF {w : Nat} (cls : BitVec w → String) (hex : BitVec w → String) (iw : Nat)
    (cc lib : BitVec w) (n : Nat) : Bool × (Unit → String) × (Unit → String) :=
  (cc == lib, fun _ => s!"int -> cc {cls cc} / lib {cls lib}",
    fun _ => s!"n={hexN iw n}: CompCert {hex cc}, library {hex lib}")

/-- Float → integer: both sides as `Option` of the unsigned bit pattern. -/
def fToInt {w : Nat} (cls : BitVec w → String) (hex : BitVec w → String) (iw : Nat)
    (cc lib : Option Nat) (x : BitVec w) : Bool × (Unit → String) × (Unit → String) :=
  (cc == lib, fun _ => s!"{cls x} -> cc {optCls iw cc} / lib {optCls iw lib}",
    fun _ => s!"x={hex x}: CompCert {optHex iw cc}, library {optHex iw lib}")

open IEEEFloat X86Float in
/-- `__builtin_fmin` / `__builtin_fmax` through CompCert's builtin semantics. -/
def ccBuiltin (b : X86.Builtins1.platform_builtin) (x y : BitVec 64) : Option (BitVec 64) :=
  match (X86.Builtins1.platform_builtin_sem b).bs_sem
      [Common.Values.val.Vfloat ⟨x⟩, Common.Values.val.Vfloat ⟨y⟩] with
  | some (Common.Values.val.Vfloat r) => some r.bits
  | _ => none

/-! lean-hardware-float's x86 operations on raw bit patterns: the library's
value types `IEEEFloat.F64`/`F32`, crossed at `ofBits`/`toBits`. -/
namespace HWB
namespace F64
private abbrev v (x : BitVec 64) : IEEEFloat.F64 := IEEEFloat.F64.ofBits x
def add (x y : BitVec 64) : BitVec 64 := (X86Float.F64.add (v x) (v y)).toBits
def sub (x y : BitVec 64) : BitVec 64 := (X86Float.F64.sub (v x) (v y)).toBits
def mul (x y : BitVec 64) : BitVec 64 := (X86Float.F64.mul (v x) (v y)).toBits
def div (x y : BitVec 64) : BitVec 64 := (X86Float.F64.div (v x) (v y)).toBits
def min (x y : BitVec 64) : BitVec 64 := (X86Float.F64.min (v x) (v y)).toBits
def max (x y : BitVec 64) : BitVec 64 := (X86Float.F64.max (v x) (v y)).toBits
def sqrt (x : BitVec 64) : BitVec 64 := (X86Float.F64.sqrt (v x)).toBits
def neg (x : BitVec 64) : BitVec 64 := (v x).neg.toBits
def abs (x : BitVec 64) : BitVec 64 := (v x).abs.toBits
def cmp (x y : BitVec 64) : IEEEFloat.Spec.Cmp := X86Float.F64.cmp (v x) (v y)
def eq (x y : BitVec 64) : Bool := X86Float.F64.eq (v x) (v y)
def lt (x y : BitVec 64) : Bool := X86Float.F64.lt (v x) (v y)
def le (x y : BitVec 64) : Bool := X86Float.F64.le (v x) (v y)
def unordered (x y : BitVec 64) : Bool := X86Float.F64.unordered (v x) (v y)
def toF32 (x : BitVec 64) : BitVec 32 := (X86Float.F64.toF32 (v x)).toBits
def ofInt32 (k : BitVec 32) : BitVec 64 := (X86Float.F64.ofInt32 (Int32.ofBitVec k)).toBits
def ofUInt32 (k : BitVec 32) : BitVec 64 := (X86Float.F64.ofUInt32 (UInt32.ofBitVec k)).toBits
def ofInt64 (k : BitVec 64) : BitVec 64 := (X86Float.F64.ofInt64 (Int64.ofBitVec k)).toBits
def ofUInt64 (k : BitVec 64) : BitVec 64 := (X86Float.F64.ofUInt64 (UInt64.ofBitVec k)).toBits
def toInt32? (x : BitVec 64) : Option Int32 := X86Float.F64.toInt32? (v x)
def toUInt32? (x : BitVec 64) : Option UInt32 := X86Float.F64.toUInt32? (v x)
def toInt64? (x : BitVec 64) : Option Int64 := X86Float.F64.toInt64? (v x)
def toUInt64? (x : BitVec 64) : Option UInt64 := X86Float.F64.toUInt64? (v x)
end F64
namespace F32
private abbrev v (x : BitVec 32) : IEEEFloat.F32 := IEEEFloat.F32.ofBits x
def add (x y : BitVec 32) : BitVec 32 := (X86Float.F32.add (v x) (v y)).toBits
def sub (x y : BitVec 32) : BitVec 32 := (X86Float.F32.sub (v x) (v y)).toBits
def mul (x y : BitVec 32) : BitVec 32 := (X86Float.F32.mul (v x) (v y)).toBits
def div (x y : BitVec 32) : BitVec 32 := (X86Float.F32.div (v x) (v y)).toBits
def min (x y : BitVec 32) : BitVec 32 := (X86Float.F32.min (v x) (v y)).toBits
def max (x y : BitVec 32) : BitVec 32 := (X86Float.F32.max (v x) (v y)).toBits
def sqrt (x : BitVec 32) : BitVec 32 := (X86Float.F32.sqrt (v x)).toBits
def neg (x : BitVec 32) : BitVec 32 := (v x).neg.toBits
def abs (x : BitVec 32) : BitVec 32 := (v x).abs.toBits
def cmp (x y : BitVec 32) : IEEEFloat.Spec.Cmp := X86Float.F32.cmp (v x) (v y)
def eq (x y : BitVec 32) : Bool := X86Float.F32.eq (v x) (v y)
def lt (x y : BitVec 32) : Bool := X86Float.F32.lt (v x) (v y)
def le (x y : BitVec 32) : Bool := X86Float.F32.le (v x) (v y)
def unordered (x y : BitVec 32) : Bool := X86Float.F32.unordered (v x) (v y)
def toF64 (x : BitVec 32) : BitVec 64 := (X86Float.F32.toF64 (v x)).toBits
def ofInt32 (k : BitVec 32) : BitVec 32 := (X86Float.F32.ofInt32 (Int32.ofBitVec k)).toBits
def ofUInt32 (k : BitVec 32) : BitVec 32 := (X86Float.F32.ofUInt32 (UInt32.ofBitVec k)).toBits
def ofInt64 (k : BitVec 64) : BitVec 32 := (X86Float.F32.ofInt64 (Int64.ofBitVec k)).toBits
def ofUInt64 (k : BitVec 64) : BitVec 32 := (X86Float.F32.ofUInt64 (UInt64.ofBitVec k)).toBits
def toInt32? (x : BitVec 32) : Option Int32 := X86Float.F32.toInt32? (v x)
def toUInt32? (x : BitVec 32) : Option UInt32 := X86Float.F32.toUInt32? (v x)
def toInt64? (x : BitVec 32) : Option Int64 := X86Float.F32.toInt64? (v x)
def toUInt64? (x : BitVec 32) : Option UInt64 := X86Float.F32.toUInt64? (v x)
end F32
end HWB

/-! ## The suite -/


def i32 (b : BitVec 64) : CompCert4Lean.Lib.Integers.Int.int := CompCert4Lean.Lib.Integers.Int.ofFin (b.truncate 32).toFin
def i64 (b : BitVec 64) : CompCert4Lean.Lib.Integers.Int64.int := CompCert4Lean.Lib.Integers.Int64.ofFin b.toFin

def ccOpt32 (o : Option CompCert4Lean.Lib.Integers.Int.int) : Option Nat := o.map fun n => (CompCert4Lean.Lib.Integers.Int.toFin n).val
def ccOpt64 (o : Option CompCert4Lean.Lib.Integers.Int64.int) : Option Nat := o.map fun n => (CompCert4Lean.Lib.Integers.Int64.toFin n).val

/-- The operations, each with its parts.  Random sample sizes are a million
per operation, except binary64 → integer, which runs 300 000 (a size kept from
when CompCert's side went through Flocq and was slow). -/
def suite (scale : Nat) : List (List (IO OpStats)) :=
  let nBin := 1000 * scale
  let nCmp := 1000 * scale
  let nUn := 1000 * scale
  let nConv := 1000 * scale
  let nToInt64 := 300 * scale
  let ie : Array (BitVec 64) := intEdges64 ++ intEdges32.map (·.signExtend 64)
    ++ intEdges32.map (·.zeroExtend 64)
  let runInt (name : String) (n : Nat) (check : BitVec 64 → Check) :=
    runUn name ie randInt n 77 check
  [ -- binary64 arithmetic
    runBin "f64.add" edges64 rand64 near64 nBin 1 (bin64 CompCert4Lean.Lib.Floats.Float.add HWB.F64.add),
    runBin "f64.sub" edges64 rand64 near64 nBin 2 (bin64 CompCert4Lean.Lib.Floats.Float.sub HWB.F64.sub),
    runBin "f64.mul" edges64 rand64 near64 nBin 3 (bin64 CompCert4Lean.Lib.Floats.Float.mul HWB.F64.mul),
    runBin "f64.div" edges64 rand64 near64 nBin 4 (bin64 CompCert4Lean.Lib.Floats.Float.div HWB.F64.div),
    runUn "f64.sqrt" edges64 rand64 nUn 5 (un64 CompCert4Lean.Lib.Floats.Float.sqrt HWB.F64.sqrt),
    runUn "f64.neg" edges64 rand64 nUn 6 (un64 CompCert4Lean.Lib.Floats.Float.neg HWB.F64.neg),
    runUn "f64.abs" edges64 rand64 nUn 7 (un64 CompCert4Lean.Lib.Floats.Float.abs HWB.F64.abs),
    runBin "f64.fmin (builtin)" edges64 rand64 near64 nCmp 8 fun x y =>
      let r := ccBuiltin .BI_fmin x y
      let l := HWB.F64.min x y
      (r == some l, fun _ => s!"{cls64 x},{cls64 y}",
        fun _ => s!"x={hex64 x} y={hex64 y}: CompCert {(r.map hex64)}, library {hex64 l}"),
    runBin "f64.fmax (builtin)" edges64 rand64 near64 nCmp 9 fun x y =>
      let r := ccBuiltin .BI_fmax x y
      let l := HWB.F64.max x y
      (r == some l, fun _ => s!"{cls64 x},{cls64 y}",
        fun _ => s!"x={hex64 x} y={hex64 y}: CompCert {(r.map hex64)}, library {hex64 l}"),
    runBin "f64.compare" edges64 rand64 near64 nCmp 10 fun x y =>
      compareCheck cls64 hex64 (CompCert4Lean.Lib.Floats.Float.compare ⟨x⟩ ⟨y⟩) (HWB.F64.cmp x y) x y,
    runBin "f64.ordered" edges64 rand64 near64 nCmp 11 fun x y =>
      boolCheck cls64 hex64 (CompCert4Lean.Lib.Floats.Float.ordered ⟨x⟩ ⟨y⟩) (!HWB.F64.unordered x y) x y ] ++
  ([comparison.Ceq, .Cne, .Clt, .Cle, .Cgt, .Cge].map fun c =>
    runBin s!"f64.cmp {cmpName c}" edges64 rand64 near64 nCmp 12 fun x y =>
      boolCheck cls64 hex64 (CompCert4Lean.Lib.Floats.Float.cmp c ⟨x⟩ ⟨y⟩)
        (libCmp HWB.F64.eq HWB.F64.lt HWB.F64.le c x y) x y) ++
  [ -- single ↔ double
    runUn "of_single" edges32 rand32 nConv 13 fun x =>
      let r := (CompCert4Lean.Lib.Floats.Float.of_single ⟨x⟩).bits
      let l := HWB.F32.toF64 x
      (r == l, fun _ => s!"{cls32 x} -> cc {cls64 r} / lib {cls64 l}",
        fun _ => s!"x={hex32 x}: CompCert {hex64 r}, library {hex64 l}"),
    runUn "to_single" edges64 rand64 nConv 14 fun x =>
      let r := (CompCert4Lean.Lib.Floats.Float.to_single ⟨x⟩).bits
      let l := HWB.F64.toF32 x
      (r == l, fun _ => s!"{cls64 x} -> cc {cls32 r} / lib {cls32 l}",
        fun _ => s!"x={hex64 x}: CompCert {hex32 r}, library {hex32 l}"),
    -- integer → binary64
    runInt "f64.of_int" nConv fun n =>
      intToF cls64 hex64 8 (CompCert4Lean.Lib.Floats.Float.of_int (i32 n)).bits (HWB.F64.ofInt32 (n.truncate 32)) (n.toNat % 2^32),
    runInt "f64.of_intu" nConv fun n =>
      intToF cls64 hex64 8 (CompCert4Lean.Lib.Floats.Float.of_intu (i32 n)).bits (HWB.F64.ofUInt32 (n.truncate 32)) (n.toNat % 2^32),
    runInt "f64.of_long" nConv fun n =>
      intToF cls64 hex64 16 (CompCert4Lean.Lib.Floats.Float.of_long (i64 n)).bits (HWB.F64.ofInt64 n) n.toNat,
    runInt "f64.of_longu" nConv fun n =>
      intToF cls64 hex64 16 (CompCert4Lean.Lib.Floats.Float.of_longu (i64 n)).bits (HWB.F64.ofUInt64 n) n.toNat,
    -- binary64 → integer
    runUn "f64.to_int" edges64 rand64 nToInt64 15 fun x =>
      fToInt cls64 hex64 8 (ccOpt32 (CompCert4Lean.Lib.Floats.Float.to_int ⟨x⟩))
        ((HWB.F64.toInt32? x).map (·.toBitVec.toNat)) x,
    runUn "f64.to_intu" edges64 rand64 nToInt64 16 fun x =>
      fToInt cls64 hex64 8 (ccOpt32 (CompCert4Lean.Lib.Floats.Float.to_intu ⟨x⟩))
        ((HWB.F64.toUInt32? x).map (·.toNat)) x,
    runUn "f64.to_long" edges64 rand64 nToInt64 17 fun x =>
      fToInt cls64 hex64 16 (ccOpt64 (CompCert4Lean.Lib.Floats.Float.to_long ⟨x⟩))
        ((HWB.F64.toInt64? x).map (·.toBitVec.toNat)) x,
    runUn "f64.to_longu" edges64 rand64 nToInt64 18 fun x =>
      fToInt cls64 hex64 16 (ccOpt64 (CompCert4Lean.Lib.Floats.Float.to_longu ⟨x⟩))
        ((HWB.F64.toUInt64? x).map (·.toNat)) x,
    -- binary32 arithmetic
    runBin "f32.add" edges32 rand32 near32 nBin 21 (bin32 CompCert4Lean.Lib.Floats.Float32.add HWB.F32.add),
    runBin "f32.sub" edges32 rand32 near32 nBin 22 (bin32 CompCert4Lean.Lib.Floats.Float32.sub HWB.F32.sub),
    runBin "f32.mul" edges32 rand32 near32 nBin 23 (bin32 CompCert4Lean.Lib.Floats.Float32.mul HWB.F32.mul),
    runBin "f32.div" edges32 rand32 near32 nBin 24 (bin32 CompCert4Lean.Lib.Floats.Float32.div HWB.F32.div),
    runUn "f32.sqrt" edges32 rand32 nUn 25 (un32 CompCert4Lean.Lib.Floats.Float32.sqrt HWB.F32.sqrt),
    runUn "f32.neg" edges32 rand32 nUn 26 (un32 CompCert4Lean.Lib.Floats.Float32.neg HWB.F32.neg),
    runUn "f32.abs" edges32 rand32 nUn 27 (un32 CompCert4Lean.Lib.Floats.Float32.abs HWB.F32.abs),
    runBin "f32.compare" edges32 rand32 near32 nCmp 30 fun x y =>
      compareCheck cls32 hex32 (CompCert4Lean.Lib.Floats.Float32.compare ⟨x⟩ ⟨y⟩) (HWB.F32.cmp x y) x y,
    runBin "f32.ordered" edges32 rand32 near32 nCmp 31 fun x y =>
      boolCheck cls32 hex32 (CompCert4Lean.Lib.Floats.Float32.ordered ⟨x⟩ ⟨y⟩) (!HWB.F32.unordered x y) x y ] ++
  ([comparison.Ceq, .Cne, .Clt, .Cle, .Cgt, .Cge].map fun c =>
    runBin s!"f32.cmp {cmpName c}" edges32 rand32 near32 nCmp 32 fun x y =>
      boolCheck cls32 hex32 (CompCert4Lean.Lib.Floats.Float32.cmp c ⟨x⟩ ⟨y⟩)
        (libCmp HWB.F32.eq HWB.F32.lt HWB.F32.le c x y) x y) ++
  [ -- integer → binary32
    runInt "f32.of_int" nConv fun n =>
      intToF cls32 hex32 8 (CompCert4Lean.Lib.Floats.Float32.of_int (i32 n)).bits (HWB.F32.ofInt32 (n.truncate 32)) (n.toNat % 2^32),
    runInt "f32.of_intu" nConv fun n =>
      intToF cls32 hex32 8 (CompCert4Lean.Lib.Floats.Float32.of_intu (i32 n)).bits (HWB.F32.ofUInt32 (n.truncate 32)) (n.toNat % 2^32),
    runInt "f32.of_long" nConv fun n =>
      intToF cls32 hex32 16 (CompCert4Lean.Lib.Floats.Float32.of_long (i64 n)).bits (HWB.F32.ofInt64 n) n.toNat,
    runInt "f32.of_longu" nConv fun n =>
      intToF cls32 hex32 16 (CompCert4Lean.Lib.Floats.Float32.of_longu (i64 n)).bits (HWB.F32.ofUInt64 n) n.toNat,
    -- binary32 → integer
    runUn "f32.to_int" edges32 rand32 nConv 35 fun x =>
      fToInt cls32 hex32 8 (ccOpt32 (CompCert4Lean.Lib.Floats.Float32.to_int ⟨x⟩))
        ((HWB.F32.toInt32? x).map (·.toBitVec.toNat)) x,
    runUn "f32.to_intu" edges32 rand32 nConv 36 fun x =>
      fToInt cls32 hex32 8 (ccOpt32 (CompCert4Lean.Lib.Floats.Float32.to_intu ⟨x⟩))
        ((HWB.F32.toUInt32? x).map (·.toNat)) x,
    runUn "f32.to_long" edges32 rand32 nConv 37 fun x =>
      fToInt cls32 hex32 16 (ccOpt64 (CompCert4Lean.Lib.Floats.Float32.to_long ⟨x⟩))
        ((HWB.F32.toInt64? x).map (·.toBitVec.toNat)) x,
    runUn "f32.to_longu" edges32 rand32 nConv 38 fun x =>
      fToInt cls32 hex32 16 (ccOpt64 (CompCert4Lean.Lib.Floats.Float32.to_longu ⟨x⟩))
        ((HWB.F32.toUInt64? x).map (·.toNat)) x ]

def padR (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')
def padL (s : String) (n : Nat) : String := String.ofList (List.replicate (n - s.length) ' ') ++ s

end FloatDiff

open FloatDiff in
def main (args : List String) : IO UInt32 := do
  let scale := (args.head? >>= String.toNat?).getD 1000
  let t0 ← IO.monoMsNow
  -- Harness self-check: pairing `add` with the library's `sub` must be caught.
  let probe := (runBin "probe" edges64 rand64 near64 0 0
    (bin64 CompCert4Lean.Lib.Floats.Float.add HWB.F64.sub)).head!
  if (← probe).mismatches == 0 then
    IO.eprintln "harness self-check failed: add vs sub reported no mismatch"
    return 2
  -- Every part runs as its own task; results print in operation order.  The
  -- `ms` column is the sum of the parts' elapsed times.
  let ops ← (suite scale).mapM fun parts => parts.mapM fun act => IO.asTask act
  let mut total := 0
  let mut bad := 0
  IO.println s!"{padR "operation" 20} {padL "cases" 10} {padL "mismatches" 10} {padL "ms" 8}"
  for parts in ops do
    let mut acc : Option OpStats := none
    for t in parts do
      let p ← IO.ofExcept (← IO.wait t)
      acc := some (match acc with | none => p | some s => s.merge p)
    let some st := acc | continue
    total := total + st.cases
    bad := bad + st.mismatches
    IO.println s!"{padR st.name 20} {padL (toString st.cases) 10} {padL (toString st.mismatches) 10} {padL (toString st.millis) 8}"
    for c in st.classes do
      IO.println s!"    [{c.count}] {c.key}\n        e.g. {c.sample}"
    (← IO.getStdout).flush
  let t1 ← IO.monoMsNow
  IO.println s!"total: {total} cases, {bad} mismatches, {t1 - t0} ms wall"
  return if bad == 0 then 0 else 1
