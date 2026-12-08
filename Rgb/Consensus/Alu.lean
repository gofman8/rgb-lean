import Rgb.Consensus.Schema
import Rgb.Consensus.Float

/-!
# AluVM

The AluVM core that runs schema routines (`rgb-aluvm` 0.11.2-rc.2 with the features rgb-consensus
enables: no `secp256k1`): its registers, the `Number` arithmetic behind them and the instruction
groups in the crate's order, each with its encoded size, its complexity and its semantics.

* Integer registers `a8` … `a1024` and byte registers `r128` … `r8192` hold a number or nothing,
  32 per width; the 16 string registers `s16` hold at most 65 535 bytes; float registers
  `f16b` … `f512`, 32 per width, hold the bits last stored and read through `RegF.read`
  (`Rgb.Consensus.Float` computes their values).
* An instruction reads registers as `Number`s (`Num`: bytes and a signed or unsigned layout) and
  stores results through `From<Number>`, which keeps `(min_bit_len + 7) / 8` bytes: a negative
  result in a signed layout loses the 0xFF bytes at its top (`Num.store`).
* `st0` starts true; `cy0` counts jumps, calls and `exec`s and fails past `u16::MAX`; the call
  stack holds at most `u16::MAX` return sites; `ca0` adds each instruction's complexity and stops
  a run at the limit `cl0`, which rgb-consensus never sets.
* Where the crate panics (listed at each instruction) the step is `panic`.
-/

namespace Rgb

/-! ## Registers -/

/-- Integer register widths (`RegA`). -/
inductive RegA where
  | a8 | a16 | a32 | a64 | a128 | a256 | a512 | a1024
  deriving DecidableEq, Repr, Inhabited

/-- Byte register widths (`RegR`). -/
inductive RegR where
  | r128 | r160 | r256 | r512 | r1024 | r2048 | r4096 | r8192
  deriving DecidableEq, Repr, Inhabited

/-- An integer or a byte register width (`RegAR`). -/
inductive RegAR where
  | a (reg : RegA)
  | r (reg : RegR)
  deriving DecidableEq, Repr, Inhabited

/-- The registers a shift amount is read from (`RegA2`). -/
inductive RegA2 where
  | a8 | a16
  deriving DecidableEq, Repr, Inhabited

/-- An integer or a float register width (`RegAF`). -/
inductive RegAF where
  | a (reg : RegA)
  | f (reg : RegF)
  deriving DecidableEq, Repr, Inhabited

def RegA.ord : RegA → Nat
  | .a8 => 0 | .a16 => 1 | .a32 => 2 | .a64 => 3 | .a128 => 4 | .a256 => 5 | .a512 => 6
  | .a1024 => 7

def RegA.bytes : RegA → Nat
  | .a8 => 1 | .a16 => 2 | .a32 => 4 | .a64 => 8 | .a128 => 16 | .a256 => 32 | .a512 => 64
  | .a1024 => 128

def RegA.bits (b : RegA) : Nat := 8 * b.bytes

def RegR.ord : RegR → Nat
  | .r128 => 0 | .r160 => 1 | .r256 => 2 | .r512 => 3 | .r1024 => 4 | .r2048 => 5 | .r4096 => 6
  | .r8192 => 7

def RegR.bytes : RegR → Nat
  | .r128 => 16 | .r160 => 20 | .r256 => 32 | .r512 => 64 | .r1024 => 128 | .r2048 => 256
  | .r4096 => 512 | .r8192 => 1024

def RegR.bits (b : RegR) : Nat := 8 * b.bytes

def RegAR.bytes : RegAR → Nat
  | .a b => b.bytes | .r b => b.bytes

def RegA2.toRegA : RegA2 → RegA
  | .a8 => .a8 | .a16 => .a16

/-- Flags of the integer arithmetic (`IntFlags`): signed operands, wrapping on overflow. -/
structure IntFlags where
  signed : Bool := false
  wrap : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The flags decoding reads back (`IntFlags::from_u2`): `wrap` comes from the bit of `signed`,
so assembled code wraps exactly when it is signed. -/
def IntFlags.decoded (f : IntFlags) : IntFlags := { f with wrap := f.signed }

/-- How `st` merges `st0` into a register (`MergeFlag`). -/
inductive MergeFlag where
  | set | add | and | or
  deriving DecidableEq, Repr, Inhabited

/-! ## amplify's `i1024`

AluVM computes signed results in amplify's 1024-bit integers: here their two's complement bits,
a `Nat` below `2 ^ 1024`, under amplify's own rules. -/

namespace I1024

def MIN : Nat := 2 ^ 1023

def isNeg (x : Nat) : Bool := x ≥ MIN

def toInt (x : Nat) : Int := if isNeg x then (x : Int) - 2 ^ 1024 else x

def ofInt (z : Int) : Nat := (z % 2 ^ 1024).toNat

/-- `wrapping_neg`, and `abs` of a negative value: `MIN` stays `MIN`. -/
def wneg (x : Nat) : Nat := (2 ^ 1024 - x) % 2 ^ 1024

/-- `overflowing_add`: no overflow is reported when either operand is `MIN`. -/
def add (x y : Nat) : Nat × Bool :=
  let r := (x + y) % 2 ^ 1024
  (r, x != MIN && y != MIN && isNeg x == isNeg y && isNeg x != isNeg r)

/-- `overflowing_sub`: the addition of `wneg y`. -/
def sub (x y : Nat) : Nat × Bool := add x (wneg y)

/-- `overflowing_mul` (Booth's algorithm): the product and whether it leaves the `i1024` range,
except that `MIN * 1` reports an overflow and `MIN * -1` is `MIN` without one. -/
def mul (x y : Nat) : Nat × Bool :=
  if x == MIN && y == 1 then (MIN, true)
  else if x == MIN && y == 2 ^ 1024 - 1 then (MIN, false)
  else
    let p := toInt x * toInt y
    (ofInt p, p < -(2 ^ 1023) || p ≥ 2 ^ 1023)

/-- `Shr` below 1024 bits: a logical shift that sets the top bit of a negative value again. -/
def shr (x s : Nat) : Nat := x >>> s ||| (if isNeg x then MIN else 0)

/-- `bits_required`: the bits of the value, or of the complement of a negative one, plus one. -/
def bits (x : Nat) : Nat :=
  let v := if isNeg x then 2 ^ 1024 - 1 - x else x
  (if v == 0 then 0 else v.log2 + 1) + 1

/-- `div_rem` by a nonzero `y`: quotient and remainder by long division of the absolute values,
`some none` for `MIN / -1`; none where amplify panics: the signs differ and the dividend needs
fewer bits than the divisor (its shift underflows), or the remainder to negate is `MIN`. -/
def divRem (x y : Nat) : Option (Option (Nat × Nat)) :=
  if isNeg y && x == MIN && y == 2 ^ 1024 - 1 then some none else
  let me := if isNeg x then wneg x else x
  let you := if isNeg y then wneg y else y
  if isNeg x == isNeg y && toInt me < toInt you then some (some (0, x))
  else if bits me < bits you then none
  else do
    let shift := bits me - bits you
    let step (acc : Option (Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat × Nat) := do
      let (me, you, q) ← acc
      if toInt me < toInt you then pure (me, shr you 1, q) else
      let (d, o) := sub me you
      if o then none else pure (d, shr you 1, q ||| 2 ^ (shift - k))
    let start := some (me, (you <<< shift) % 2 ^ 1024, 0)
    let (me, _, q) ← (List.range (shift + 1)).foldl step start
    let q ← if isNeg x == isNeg y then some q else if q == MIN then none else some (wneg q)
    let r ← if !isNeg x then some me else if me == MIN then none else some (wneg me)
    pure (some (q, r))

/-- `checked_div`, or `checked_div_euclid`, which moves the quotient of a negative remainder one
step away from the divisor's sign. -/
def div (euclid : Bool) (x y : Nat) : Option (Option Nat) :=
  (divRem x y).map (·.map fun (q, r) =>
    if !euclid || !isNeg r then q
    else if !isNeg y && y != 0 then (q + 2 ^ 1024 - 1) % 2 ^ 1024 else (q + 1) % 2 ^ 1024)

end I1024

/-! ## Numbers -/

/-- An AluVM `Number`: `bytes` little-endian bytes holding `v`, in a signed or unsigned layout. -/
structure Num where
  v : Nat
  bytes : Nat
  signed : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Num

def byte (n : Num) (i : Nat) : Nat := n.v / 2 ^ (8 * i) % 256

/-- The top bit of the layout is set (the sign bit of a signed layout). -/
def top (n : Num) : Bool := n.bytes > 0 && n.byte (n.bytes - 1) ≥ 128

/-- `is_positive`: always for an unsigned layout; nonzero with a clear sign bit for a signed one. -/
def isPositive (n : Num) : Bool := !n.signed || (n.v != 0 && !n.top)

def isNegative (n : Num) : Bool := n.v != 0 && !n.isPositive

/-- Bits of a byte value. -/
def bitLen8 (b : Nat) : Nat := if b == 0 then 0 else Nat.log2 b + 1

/-- `min_bit_len`: bits below the run of top bytes that only repeat the sign (0x00, or 0xFF for a
negative value), plus one for a signed layout. -/
def minBitLen (n : Num) : Nat :=
  if n.bytes == 0 then 0 else
  let neg := n.isNegative
  let fill := if neg then 255 else 0
  let empty := ((List.range n.bytes).reverse.takeWhile (n.byte · == fill)).length
  let index := if n.bytes > empty then n.bytes - empty - 1 else 0
  let head := if neg then bitLen8 (255 - n.byte index) else bitLen8 (n.byte index)
  index * 8 + head + (if n.signed then 1 else 0)

/-- `reshape`: a negative signed value widened into a signed layout takes 0xFF bytes; any other
change keeps the low bytes of the new length and reports whether the value fit. -/
def reshape (n : Num) (bytes : Nat) (signed : Bool) : Num × Bool :=
  if n.bytes == bytes && n.signed == signed then (n, true)
  else if n.signed && signed && !n.isPositive && n.bytes < bytes then
    (⟨n.v + (2 ^ (8 * bytes) - 2 ^ (8 * n.bytes)), bytes, true⟩, true)
  else (⟨n.v % 2 ^ (8 * bytes), bytes, signed⟩, n.minBitLen ≤ 8 * bytes)

/-- `From<Number>` into `w` bytes (a register, `u1024`): the low `(min_bit_len + 7) / 8` bytes;
none where its width assert panics. -/
def store (n : Num) (w : Nat) : Option Nat :=
  let m := n.minBitLen
  if m > 8 * w then none else some (n.v % 2 ^ (8 * ((m + 7) / 8)))

/-- `to_u1024_bytes`; none where it panics (a value of more than 1024 bits). -/
def toU1024 (n : Num) : Option Nat := n.store 128

/-- `to_i1024_bytes`: two's complement of the layout, the sign from its top byte. -/
def toInt (n : Num) : Int := if n.top then (n.v : Int) - 2 ^ (8 * n.bytes) else n.v

/-- `to_i1024_bytes` as `i1024` bits. -/
def toI1024 (n : Num) : Nat := I1024.ofInt n.toInt

/-- `Ord for Number` on integers of one layout: a positive value is above a non-positive one,
otherwise the `to_u1024_bytes` values compare; none where that conversion panics. -/
def cmp (a b : Num) : Option Ordering :=
  match a.isPositive, b.isPositive with
  | true, false => some .gt
  | false, true => some .lt
  | _, _ => do
    let x ← a.toU1024
    let y ← b.toU1024
    pure (compare x y)

/-- Integer operations computed in 1024 bits. -/
inductive IntOp where
  | add | sub | mul
  deriving DecidableEq, Repr

/-- `int_add`, `int_sub`, `int_mul` of two values of one layout: in `i1024` (signed, by amplify's
rules) or `u1024` (unsigned, where a negative difference is none), none on its overflow; a result
that does not fit the layout is none unless `wrap`, which keeps its low bytes. -/
def intOp (op : IntOp) (flags : IntFlags) (x y : Num) : Option Num :=
  let fit (n : Num) : Option Num :=
    let (n', ok) := n.reshape x.bytes flags.signed
    if ok || flags.wrap then some n' else none
  if flags.signed then
    let (a, b) := (x.toI1024, y.toI1024)
    let (r, o) := match op with
      | .add => I1024.add a b | .sub => I1024.sub a b | .mul => I1024.mul a b
    if o then none else fit ⟨r, 128, true⟩
  else
    let r : Option Nat := match op with
      | .add => some (x.v + y.v)
      | .sub => if y.v ≤ x.v then some (x.v - y.v) else none
      | .mul => some (x.v * y.v)
    match r with
    | some r => if r < 2 ^ 1024 then fit ⟨r, 128, false⟩ else none
    | none => none

/-- `int_div`: none for a zero divisor, zero for a zero dividend; signed divides toward zero, or
Euclidean with `wrap` (`I1024.div`), and must fit; unsigned takes the floor and a signed layout
of the width. None outside where `I1024.divRem` panics. -/
def intDiv (flags : IntFlags) (x y : Num) : Option (Option Num) :=
  if y.v == 0 then some none
  else if x.v == 0 then some (some ⟨0, x.bytes, x.signed⟩)
  else if flags.signed then
    (I1024.div flags.wrap x.toI1024 y.toI1024).map (·.bind fun q =>
      let (n, ok) := (⟨q, 128, true⟩ : Num).reshape x.bytes true
      if ok then some n else none)
  else some (some ((⟨x.v / y.v, 128, false⟩ : Num).reshape x.bytes true).1)

/-- `rem`: up to 128 bits both values read as `i128` (the sign from their top bytes) and the
remainder takes the dividend's sign; none (inside) for a zero divisor; none (outside) where Rust
panics: a dividend or a divisor register over 128 bits, `i128::MIN % -1`. -/
def rem (x y : Num) : Option (Option Num) :=
  if y.v == 0 then some none
  else if x.bytes > 16 || y.bytes > 16 then none
  else
    let (a, b) := (x.toInt, y.toInt)
    if a == -(2 ^ 127) && b == -1 then none
    else some (some ⟨(Int.tmod a b % 2 ^ 128).toNat, 16, true⟩)

/-- Bits `0 … w - 1` in reverse order. -/
def revBits (v w : Nat) : Nat :=
  (List.range w).foldl (fun acc i => if v.testBit i then acc ||| 1 <<< (w - 1 - i) else acc) 0

/-- Rotate the `w` bits of `v` left by `s`. -/
def rotl (v w s : Nat) : Nat :=
  let s := s % w
  ((v <<< s) ||| (v >>> (w - s))) % 2 ^ w

/-- Rotate the `w` bits of `v` right by `s`. -/
def rotr (v w s : Nat) : Nat :=
  let s := s % w
  ((v >>> s) ||| (v <<< (w - s))) % 2 ^ w

end Num

/-- `n` stand-in bytes for the hash `alg` of `data`: 64-bit lanes built on the model's digest of the
data (`Digest.fingerprint`), which the model assumes free of collisions. -/
def aluDigest (alg : String) (data : Bytes) (n : Nat) : Bytes :=
  let d := Digest.of ("aluvm:" ++ alg) [encode data]
  ((List.range ((n + 7) / 8)).flatMap fun i =>
    Bytes.le (Digest.fingerprint ⟨d.tag ++ "#" ++ toString i, d.data⟩).toNat 8).take n

/-! ## Register state -/

/-- `CoreRegs`: registers, status, counters and the call stack. -/
structure CoreRegs where
  /-- Integer registers, 32 per width in `RegA.ord` order. -/
  aRegs : Array (Option Nat) := .replicate 256 none
  /-- Byte registers, 32 per width in `RegR.ord` order. -/
  rRegs : Array (Option Nat) := .replicate 256 none
  /-- String registers `s16`. -/
  sRegs : Array (Option Bytes) := .replicate 16 none
  /-- Float registers, 32 per width in `RegF.ord` order: the bits last stored. -/
  fRegs : Array (Option Nat) := .replicate 256 none
  st0 : Bool := true
  /-- Jumps, calls and `exec`s taken (a `u16`). -/
  cy0 : Nat := 0
  /-- Accumulated complexity (a saturating `u64`). -/
  ca0 : Nat := 0
  /-- Complexity limit; rgb-consensus sets none. -/
  cl0 : Option Nat := none
  /-- Return sites, the top first. -/
  cs0 : List LibSite := []
  /-- Return sites held (a `u16`). -/
  cp0 : Nat := 0
  deriving Inhabited

namespace CoreRegs

def getA (r : CoreRegs) (b : RegA) (i : Nat) : Option Nat := r.aRegs.getD (b.ord * 32 + i % 32) none

def setA (r : CoreRegs) (b : RegA) (i : Nat) (v : Option Nat) : CoreRegs :=
  { r with aRegs := r.aRegs.setIfInBounds (b.ord * 32 + i % 32) v }

def getR (r : CoreRegs) (b : RegR) (i : Nat) : Option Nat := r.rRegs.getD (b.ord * 32 + i % 32) none

def setR (r : CoreRegs) (b : RegR) (i : Nat) (v : Option Nat) : CoreRegs :=
  { r with rRegs := r.rRegs.setIfInBounds (b.ord * 32 + i % 32) v }

def s16 (r : CoreRegs) (i : Nat) : Option Bytes := r.sRegs.getD (i % 16) none

def setS16 (r : CoreRegs) (i : Nat) (v : Option Bytes) : CoreRegs :=
  { r with sRegs := r.sRegs.setIfInBounds (i % 16) v }

def setF (r : CoreRegs) (b : RegF) (i : Nat) (v : Option Nat) : CoreRegs :=
  { r with fRegs := r.fRegs.setIfInBounds (b.ord * 32 + i % 32) v }

/-- `get_n` of a float register: the stored bits as `RegF.read` reads them. -/
def getF (r : CoreRegs) (b : RegF) (i : Nat) : Option Nat :=
  (r.fRegs.getD (b.ord * 32 + i % 32) none).bind b.read

def a8 (r : CoreRegs) (i : Nat) : Option Nat := r.getA .a8 i
def a16 (r : CoreRegs) (i : Nat) : Option Nat := r.getA .a16 i
def a32 (r : CoreRegs) (i : Nat) : Option Nat := r.getA .a32 i
def a64 (r : CoreRegs) (i : Nat) : Option Nat := r.getA .a64 i

def getAR (r : CoreRegs) : RegAR → Nat → Option Nat
  | .a b, i => r.getA b i | .r b, i => r.getR b i

def setAR (r : CoreRegs) : RegAR → Nat → Option Nat → CoreRegs
  | .a b, i, v => r.setA b i v | .r b, i, v => r.setR b i v

/-- `get_n`: a register as an unsigned `Number` of its width. -/
def numA (r : CoreRegs) (b : RegA) (i : Nat) : Option Num :=
  (r.getA b i).map (⟨·, b.bytes, false⟩)

def numR (r : CoreRegs) (b : RegR) (i : Nat) : Option Num :=
  (r.getR b i).map (⟨·, b.bytes, false⟩)

def numAR (r : CoreRegs) (b : RegAR) (i : Nat) : Option Num :=
  (r.getAR b i).map (⟨·, b.bytes, false⟩)

/-- `set_n`: store a number or clear; none where the conversion panics. -/
def setNum (r : CoreRegs) (b : RegAR) (i : Nat) : Option Num → Option CoreRegs
  | none => some (r.setAR b i none)
  | some n => (n.store b.bytes).map fun v => r.setAR b i (some v)

/-- Fail (`ExecStep::Fail`): `st0 := false`. -/
def failed (r : CoreRegs) : CoreRegs := { r with st0 := false }

def withSt (r : CoreRegs) (b : Bool) : CoreRegs := { r with st0 := b }

/-- `CoreRegs::jmp`: count a jump; past `u16::MAX` none. -/
def jmp (r : CoreRegs) : Option CoreRegs :=
  if r.cy0 < Bound.u16 then some { r with cy0 := r.cy0 + 1 } else none

/-- `CoreRegs::call`: count the call and push its return site; none past either bound. -/
def call (r : CoreRegs) (ret : LibSite) : Option CoreRegs :=
  if r.cy0 < Bound.u16 && r.cp0 < Bound.u16 then
    some { r with cy0 := r.cy0 + 1, cs0 := ret :: r.cs0, cp0 := r.cp0 + 1 }
  else none

/-- `CoreRegs::ret`: pop the top return site. -/
def ret? (r : CoreRegs) : Option (LibSite × CoreRegs) :=
  match r.cs0 with
  | back :: rest => some (back, { r with cs0 := rest, cp0 := r.cp0 - 1 })
  | [] => none

end CoreRegs

/-- What an instruction does next (`ExecStep`), or the Rust panic that ends a run. -/
inductive AluStep where
  | next (r : CoreRegs)
  | jump (r : CoreRegs) (pos : Nat)
  | call (r : CoreRegs) (site : LibSite)
  | stop (r : CoreRegs)
  | panic

/-- Continue, or panic where the result is none. -/
def AluStep.ofOpt : Option CoreRegs → AluStep
  | some r => .next r | none => .panic

/-! ## Control flow -/

/-- `ControlFlowOp`. -/
inductive ControlFlowOp where
  | fail
  | test
  | jmp (pos : Nat)
  | jif (pos : Nat)
  /-- Push the site after this instruction and jump. -/
  | routine (pos : Nat)
  /-- Push the site after this instruction and continue in a library. -/
  | call (site : LibSite)
  /-- Continue in a library. -/
  | exec (site : LibSite)
  | ret
  deriving DecidableEq, Repr, Inhabited

namespace ControlFlowOp

def size : ControlFlowOp → Nat
  | .fail | .test | .ret => 1 | .jmp _ | .jif _ | .routine _ => 3 | .call _ | .exec _ => 4

/-- The instruction at `site`; a failed count or push fails with `st0 := false`. -/
def eval (r : CoreRegs) (site : LibSite) : ControlFlowOp → AluStep
  | .fail => .stop r.failed
  | .test => if r.st0 then .next r else .stop r.failed
  | .jmp pos => match r.jmp with | some r => .jump r pos | none => .stop r.failed
  | .jif pos =>
    if r.st0 then match r.jmp with | some r => .jump r pos | none => .stop r.failed else .next r
  | .routine pos => match r.call ⟨site.lib, site.offset + 3⟩ with
    | some r => .jump r pos
    | none => .stop r.failed
  | .call target => match r.call ⟨site.lib, site.offset + 4⟩ with
    | some r => .call r target
    | none => .stop r.failed
  | .exec target => match r.jmp with | some r => .call r target | none => .stop r.failed
  | .ret => match r.ret? with
    | some (back, r) => .call r back
    | none => .stop r

end ControlFlowOp

/-! ## Put -/

/-- `PutOp`. A value is `none` where the data segment is too short for it; a value outside its
register reads the same way. -/
inductive PutOp where
  | clrA (reg : RegA) (idx : Nat)
  | clrF (reg : RegF) (idx : Nat)
  | clrR (reg : RegR) (idx : Nat)
  | putA (reg : RegA) (idx : Nat) (val : Option Nat)
  /-- A float register keeps the bits as they are; a NaN reads as empty. -/
  | putF (reg : RegF) (idx : Nat) (val : Option Nat)
  | putR (reg : RegR) (idx : Nat) (val : Option Nat)
  /-- Put into an empty register; a set one is kept and fails a value. -/
  | putIfA (reg : RegA) (idx : Nat) (val : Option Nat)
  | putIfR (reg : RegR) (idx : Nat) (val : Option Nat)
  deriving DecidableEq, Repr, Inhabited

namespace PutOp

def size : PutOp → Nat
  | .clrA .. | .clrF .. | .clrR .. => 2 | _ => 4

def eval (r : CoreRegs) : PutOp → CoreRegs
  | .clrA reg i => r.setA reg i none
  | .clrF reg i => r.setF reg i none
  | .clrR reg i => r.setR reg i none
  | .putA reg i v => put (.a reg) i (v.filter (· < 2 ^ reg.bits))
  | .putF reg i v =>
    let v := v.filter (· < 2 ^ reg.bits)
    let r := r.setF reg i v
    if v.isSome then r else r.failed
  | .putR reg i v => put (.r reg) i (v.filter (· < 2 ^ reg.bits))
  | .putIfA reg i v => putIf (.a reg) i (v.filter (· < 2 ^ reg.bits))
  | .putIfR reg i v => putIf (.r reg) i (v.filter (· < 2 ^ reg.bits))
where
  put (b : RegAR) (i : Nat) (v : Option Nat) : CoreRegs :=
    let r := r.setAR b i v
    if v.isSome then r else r.failed
  putIf (b : RegAR) (i : Nat) (v : Option Nat) : CoreRegs :=
    match r.getAR b i with
    | none => put b i v
    | some _ => if v.isSome then r.failed else r

end PutOp

/-! ## Move -/

/-- `MoveOp`. -/
inductive MoveOp where
  /-- Copy `idx1` to `idx2`, then clear `idx1`. -/
  | movA (reg : RegA) (idx1 idx2 : Nat)
  | dupA (reg : RegA) (idx1 idx2 : Nat)
  | swpA (reg : RegA) (idx1 idx2 : Nat)
  /-- Float moves copy the read value: a NaN empties, -0 becomes +0. -/
  | movF (reg : RegF) (idx1 idx2 : Nat)
  | dupF (reg : RegF) (idx1 idx2 : Nat)
  | swpF (reg : RegF) (idx1 idx2 : Nat)
  | movR (reg : RegR) (idx1 idx2 : Nat)
  | dupR (reg : RegR) (idx1 idx2 : Nat)
  /-- Copy into another width: `st0` says the value fit; a wider one keeps its low bytes. -/
  | cpyA (sreg : RegA) (sidx : Nat) (dreg : RegA) (didx : Nat)
  /-- `cpy` into a signed layout, stored through `From<Number>`. -/
  | cnvA (sreg : RegA) (sidx : Nat) (dreg : RegA) (didx : Nat)
  /-- Between float widths (`RegF.cnv`). -/
  | cnvF (sreg : RegF) (sidx : Nat) (dreg : RegF) (didx : Nat)
  | cpyR (sreg : RegR) (sidx : Nat) (dreg : RegR) (didx : Nat)
  /-- Swap an integer and a byte register, each reshaped to the other's width. -/
  | spyAR (sreg : RegA) (sidx : Nat) (dreg : RegR) (didx : Nat)
  /-- Integer to float: a set register panics (`todo!`). -/
  | cnvAF (sreg : RegA) (sidx : Nat) (dreg : RegF) (didx : Nat)
  /-- Float to integer (`RegF.toInt`). -/
  | cnvFA (sreg : RegF) (sidx : Nat) (dreg : RegA) (didx : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace MoveOp

def size (_ : MoveOp) : Nat := 3

/-- Reshape an optional value (`MaybeNumber::reshape`: nothing always fits). -/
def reshapeOpt (n : Option Num) (bytes : Nat) (signed : Bool) : Option Num × Bool :=
  match n with
  | none => (none, true)
  | some n => let (n', ok) := n.reshape bytes signed; (some n', ok)

/-- Copy through a reshape (`cpy`, `cnv`); `st0` says the value fit. -/
def copy (r : CoreRegs) (sreg : RegAR) (sidx : Nat) (dreg : RegAR) (didx : Nat) (signed : Bool) :
    AluStep :=
  let (v, ok) := reshapeOpt (r.numAR sreg sidx) dreg.bytes signed
  .ofOpt (({ r with st0 := ok } : CoreRegs).setNum dreg didx v)

def eval (r : CoreRegs) : MoveOp → AluStep
  | .movA reg i j => .next ((r.setA reg j (r.getA reg i)).setA reg i none)
  | .dupA reg i j => .next (r.setA reg j (r.getA reg i))
  | .swpA reg i j => .next ((r.setA reg j (r.getA reg i)).setA reg i (r.getA reg j))
  | .movF reg i j => .next ((r.setF reg j (r.getF reg i)).setF reg i none)
  | .dupF reg i j => .next (r.setF reg j (r.getF reg i))
  | .swpF reg i j => .next ((r.setF reg j (r.getF reg i)).setF reg i (r.getF reg j))
  | .movR reg i j => .next ((r.setR reg j (r.getR reg i)).setR reg i none)
  | .dupR reg i j => .next (r.setR reg j (r.getR reg i))
  | .cpyA s i d j => copy r (.a s) i (.a d) j false
  | .cnvA s i d j => copy r (.a s) i (.a d) j true
  | .cnvF s i d j => match r.getF s i with
    | none => .next ((r.withSt true).setF d j none)
    | some a => match s.cnv d a with
      | some (v, ok) => .next ((r.withSt ok).setF d j (some v))
      | none => .panic
  | .cpyR s i d j => copy r (.r s) i (.r d) j false
  | .spyAR s i d j =>
    -- the second reshape runs only when the first value fit (`&&`)
    let (v1, ok1) := reshapeOpt (r.numA s i) d.bytes false
    let (v2, ok2) := if ok1 then reshapeOpt (r.numR d j) s.bytes false else (r.numR d j, false)
    .ofOpt do
      let r ← ({ r with st0 := ok1 && ok2 } : CoreRegs).setNum (.r d) j v1
      r.setNum (.a s) i v2
  | .cnvAF s i d j => match r.getA s i with
    | none => .next ((r.withSt true).setF d j none)
    | some _ => .panic
  | .cnvFA s i d j => match r.getF s i with
    | none => .next ((r.withSt true).setA d j none)
    | some a => match s.toInt a d.bytes with
      | some (v, ok) => .next ((r.withSt ok).setA d j (some v))
      | none => .panic

end MoveOp

/-! ## Compare -/

/-- `CmpOp`. -/
inductive CmpOp where
  /-- `st0 :=` the first value is greater in `Num.cmp`'s order of the unsigned or (`signed`)
  signed layout; false with an empty register. -/
  | gtA (signed : Bool) (reg : RegA) (idx1 idx2 : Nat)
  | ltA (signed : Bool) (reg : RegA) (idx1 idx2 : Nat)
  /-- `st0 :=` the first float is greater (`RegF.order`, exact or `rounding`); false with an
  empty register. -/
  | gtF (rounding : Bool) (reg : RegF) (idx1 idx2 : Nat)
  | ltF (rounding : Bool) (reg : RegF) (idx1 idx2 : Nat)
  | gtR (reg : RegR) (idx1 idx2 : Nat)
  | ltR (reg : RegR) (idx1 idx2 : Nat)
  /-- `st0 :=` equal values; `noneEq` where either register is empty. -/
  | eqA (noneEq : Bool) (reg : RegA) (idx1 idx2 : Nat)
  /-- `st0 :=` both floats set with the same read bits, under either flag. -/
  | eqF (rounding : Bool) (reg : RegF) (idx1 idx2 : Nat)
  | eqR (noneEq : Bool) (reg : RegR) (idx1 idx2 : Nat)
  | ifzA (reg : RegA) (idx : Nat)
  | ifzR (reg : RegR) (idx : Nat)
  | ifnA (reg : RegA) (idx : Nat)
  | ifnR (reg : RegR) (idx : Nat)
  /-- Merge `st0` (as 0 or 1) into a register; adding it to a register above `a8` panics. -/
  | st (flag : MergeFlag) (reg : RegA) (idx : Nat)
  | stInv
  deriving DecidableEq, Repr, Inhabited

namespace CmpOp

def size : CmpOp → Nat
  | .ifzA .. | .ifzR .. | .ifnA .. | .ifnR .. | .st .. => 2 | .stInv => 1 | _ => 3

/-- `st0 :=` the comparison of two set values is `o`; false with an empty one; a value over 1024
bits panics. -/
def order (r : CoreRegs) (a b : Option Num) (o : Ordering) : AluStep :=
  match a, b with
  | some x, some y => match x.cmp y with
    | some c => .next { r with st0 := c == o }
    | none => .panic
  | _, _ => .next { r with st0 := false }

def eval (r : CoreRegs) : CmpOp → AluStep
  | .gtA sg reg i j => order r (signedAs sg (r.numA reg i)) (signedAs sg (r.numA reg j)) .gt
  | .ltA sg reg i j => order r (signedAs sg (r.numA reg i)) (signedAs sg (r.numA reg j)) .lt
  | .gtF rd reg i j => orderF rd reg i j .gt
  | .ltF rd reg i j => orderF rd reg i j .lt
  | .gtR reg i j => order r (r.numR reg i) (r.numR reg j) .gt
  | .ltR reg i j => order r (r.numR reg i) (r.numR reg j) .lt
  | .eqA e reg i j => .next { r with st0 := eq e (r.getA reg i) (r.getA reg j) }
  | .eqF _ reg i j => .next { r with st0 := eq false (r.getF reg i) (r.getF reg j) }
  | .eqR e reg i j => .next { r with st0 := eq e (r.getR reg i) (r.getR reg j) }
  | .ifzA reg i => .next { r with st0 := r.getA reg i == some 0 }
  | .ifzR reg i => .next { r with st0 := r.getR reg i == some 0 }
  | .ifnA reg i => .next { r with st0 := (r.getA reg i).isNone }
  | .ifnR reg i => .next { r with st0 := (r.getR reg i).isNone }
  | .st flag reg i =>
    let st := if r.st0 then 1 else 0
    match r.getA reg i, flag with
    | none, _ | _, .set => .next (r.setA reg i (some st))
    -- `int_add` asserts one layout: `st0` is a `u8`
    | some v, .add =>
      if reg.bytes == 1 then .next (r.setA reg i (some (if v + st < 256 then v + st else v)))
      else .panic
    | some v, .and => .next (r.setA reg i (some (v &&& st)))
    | some v, .or => .next (r.setA reg i (some (v ||| st)))
  | .stInv => .next { r with st0 := !r.st0 }
where
  signedAs (sg : Bool) (n : Option Num) : Option Num := n.map fun n => { n with signed := sg }
  orderF (rd : Bool) (reg : RegF) (i j : Nat) (o : Ordering) : AluStep :=
    match r.getF reg i, r.getF reg j with
    | some a, some b => match reg.order rd a b with
      | some c => .next { r with st0 := c == o }
      | none => .panic
    | _, _ => .next { r with st0 := false }
  eq (noneEq : Bool) : Option Nat → Option Nat → Bool
    | some x, some y => x == y
    | _, _ => noneEq

end CmpOp

/-! ## Arithmetic -/

/-- `ArithmeticOp`. Each sets `st0` to whether it stored a value. -/
inductive ArithmeticOp where
  /-- `reg[srcdst] := reg[src] + reg[srcdst]`. -/
  | addA (flags : IntFlags) (reg : RegA) (src srcdst : Nat)
  /-- `reg[srcdst] := reg[src] + reg[srcdst]`, rounded by `round` (`RegF.arith`). -/
  | addF (round : FRound) (reg : RegF) (src srcdst : Nat)
  /-- `reg[srcdst] := reg[src] - reg[srcdst]`. -/
  | subA (flags : IntFlags) (reg : RegA) (src srcdst : Nat)
  | subF (round : FRound) (reg : RegF) (src srcdst : Nat)
  | mulA (flags : IntFlags) (reg : RegA) (src srcdst : Nat)
  | mulF (round : FRound) (reg : RegF) (src srcdst : Nat)
  /-- `reg[srcdst] := reg[src] / reg[srcdst]`. -/
  | divA (flags : IntFlags) (reg : RegA) (src srcdst : Nat)
  | divF (round : FRound) (reg : RegF) (src srcdst : Nat)
  /-- `reg2[idx2] := reg1[idx1] % reg2[idx2]`. -/
  | rem (reg1 : RegA) (idx1 : Nat) (reg2 : RegA) (idx2 : Nat)
  /-- Add a step in `-128 … 127`, unsigned and checked. -/
  | stp (reg : RegA) (idx : Nat) (step : Int)
  /-- Negation: none for an unsigned integer; a float flips its sign (`RegF.neg`). -/
  | neg (reg : RegAF) (idx : Nat)
  /-- Absolute value: an unsigned integer is kept; a float loses its sign (`RegF.abs`). -/
  | abs (reg : RegAF) (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace ArithmeticOp

def size : ArithmeticOp → Nat
  | .neg .. | .abs .. => 2 | _ => 3

/-- The instruction decoding its bytes yields: integer flags as `IntFlags.decoded` reads them. -/
def decoded : ArithmeticOp → ArithmeticOp
  | .addA f r s d => .addA f.decoded r s d
  | .subA f r s d => .subA f.decoded r s d
  | .mulA f r s d => .mulA f.decoded r s d
  | .divA f r s d => .divA f.decoded r s d
  | op => op

/-- `InstructionSet::complexity`: float operations 10, the rest 1. -/
def complexity : ArithmeticOp → Nat
  | .addF .. | .subF .. | .mulF .. | .divF .. => 10 | _ => 1

/-- Store a result in `reg[idx]` and set `st0` to whether there was one. -/
def result (r : CoreRegs) (reg : RegA) (idx : Nat) (n : Option Num) : AluStep :=
  .ofOpt (({ r with st0 := n.isSome } : CoreRegs).setNum (.a reg) idx n)

/-- Store a float result in `reg[idx]` and set `st0` to whether there was one. -/
def resultF (r : CoreRegs) (reg : RegF) (idx : Nat) (v : Option Nat) : AluStep :=
  .next ((r.withSt v.isSome).setF reg idx v)

def eval (r : CoreRegs) : ArithmeticOp → AluStep
  | .addA f reg s d => result r reg d (both reg s d fun x y => Num.intOp .add f x y)
  | .addF rd reg s d => floatOp reg .add rd s d
  | .subA f reg s d => result r reg d (both reg s d fun x y => Num.intOp .sub f x y)
  | .subF rd reg s d => floatOp reg .sub rd s d
  | .mulA f reg s d => result r reg d (both reg s d fun x y => Num.intOp .mul f x y)
  | .mulF rd reg s d => floatOp reg .mul rd s d
  | .divA f reg s d => match r.numA reg s, r.numA reg d with
    | some x, some y => match Num.intDiv f x y with
      | some n => result r reg d n
      | none => .panic
    | _, _ => result r reg d none
  | .divF rd reg s d => floatOp reg .div rd s d
  | .rem reg1 i reg2 j => match r.numA reg1 i, r.numA reg2 j with
    | some x, some y => match Num.rem x y with
      | some n => result r reg2 j n
      | none => .panic
    | _, _ => result r reg2 j none
  | .stp reg i step =>
    let n := (r.numA reg i).bind fun x =>
      let k : Num := ⟨step.natAbs, x.bytes, false⟩
      if step < 0 then Num.intOp .sub {} x k else Num.intOp .add {} x k
    result r reg i n
  | .neg (.a reg) i => result r reg i none
  | .neg (.f reg) i => resultF r reg i ((r.getF reg i).bind reg.neg)
  | .abs (.a reg) i => result r reg i (r.numA reg i)
  | .abs (.f reg) i => resultF r reg i ((r.getF reg i).bind reg.abs)
where
  both (reg : RegA) (s d : Nat) (f : Num → Num → Option Num) : Option Num :=
    match r.numA reg s, r.numA reg d with
    | some x, some y => f x y
    | _, _ => none
  floatOp (reg : RegF) (o : FOp) (rd : FRound) (s d : Nat) : AluStep :=
    match r.getF reg s, r.getF reg d with
    | some a, some b => match reg.arith o rd a b with
      | some v => resultF r reg d v
      | none => .panic
    | _, _ => resultF r reg d none

end ArithmeticOp

/-! ## Bitwise -/

/-- `BitwiseOp`. -/
inductive BitwiseOp where
  | and (reg : RegAR) (src1 src2 dst : Nat)
  | or (reg : RegAR) (src1 src2 dst : Nat)
  | xor (reg : RegAR) (src1 src2 dst : Nat)
  | not (reg : RegAR) (idx : Nat)
  /-- Shift left by `a8`/`a16[shift]`; `st0 :=` the top bit before. -/
  | shl (a2 : RegA2) (shift : Nat) (reg : RegAR) (idx : Nat)
  /-- Shift right, by amplify's `i1024` rule (`I1024.shr`) when `signed`; `st0 :=` the low bit
  before. -/
  | shrA (signed : Bool) (a2 : RegA2) (shift : Nat) (reg : RegA) (idx : Nat)
  | shrR (a2 : RegA2) (shift : Nat) (reg : RegR) (idx : Nat)
  /-- Rotate left; `st0 :=` the top bit before. -/
  | scl (a2 : RegA2) (shift : Nat) (reg : RegAR) (idx : Nat)
  /-- Rotate right; `st0 :=` the low bit before. -/
  | scr (a2 : RegA2) (shift : Nat) (reg : RegAR) (idx : Nat)
  /-- Reverse the bit order. -/
  | revA (reg : RegA) (idx : Nat)
  | revR (reg : RegR) (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace BitwiseOp

def size : BitwiseOp → Nat
  | .not .. | .revA .. | .revR .. => 2 | _ => 3

/-- `regs.op`: both values to `u1024` (a panic over 1024 bits), the result stored or cleared. -/
def binary (r : CoreRegs) (reg : RegAR) (s1 s2 d : Nat) (f : Nat → Nat → Nat) : AluStep :=
  match r.numAR reg s1, r.numAR reg s2 with
  | some x, some y => match x.toU1024, y.toU1024 with
    | some a, some b => .ofOpt (r.setNum reg d (some ⟨f a b, 128, false⟩))
    | _, _ => .panic
  | _, _ => .next (r.setAR reg d none)

/-- The shift amount of a byte register: an empty one shifts by 0. -/
def amount (r : CoreRegs) (a2 : RegA2) (shift : Nat) : Nat := (r.getA a2.toRegA shift).getD 0

/-- Shift or rotate an integer register by a set amount register (`regs.op`); `st0 :=` the top bit
first, read from a 1-byte zero for an empty register, which panics above `a8`. -/
def opA (r : CoreRegs) (a2 : RegA2) (shift : Nat) (reg : RegA) (idx : Nat)
    (f : Nat → Nat → Nat) : AluStep :=
  match r.getA reg idx with
  | none => if reg.bytes > 1 then .panic else .next (r.failed.setA reg idx none)
  | some v =>
    let r := r.withSt (v / 2 ^ (reg.bits - 1) % 2 == 1)
    match r.getA a2.toRegA shift with
    | some s => .next (r.setA reg idx (some (f v s % 2 ^ reg.bits)))
    | none => .next (r.setA reg idx none)

def eval (r : CoreRegs) : BitwiseOp → AluStep
  | .and reg a b d => binary r reg a b d (· &&& ·)
  | .or reg a b d => binary r reg a b d (· ||| ·)
  | .xor reg a b d => binary r reg a b d (· ^^^ ·)
  | .not reg i => .next (r.setAR reg i ((r.getAR reg i).map (· ^^^ (2 ^ (8 * reg.bytes) - 1))))
  | .shl a2 sh (.a reg) i => opA r a2 sh reg i fun v s => v <<< s
  | .shl a2 sh (.r reg) i => match r.getR reg i with
    | some v => .next ((r.setR reg i (some ((v <<< amount r a2 sh) % 2 ^ reg.bits))).withSt
        (v / 2 ^ (reg.bits - 1) % 2 == 1))
    | none => .next r
  | .shrA sg a2 sh reg i => match r.getA a2.toRegA sh, r.numA reg i with
    | some s, some x =>
      let r := r.withSt (x.v % 2 == 1)
      if sg then
        let q := if s ≥ 1024 then 0 else I1024.shr x.toI1024 s
        .ofOpt (r.setNum (.a reg) i (some ((⟨q, 128, true⟩ : Num).reshape reg.bytes true).1))
      else .next (r.setA reg i (some (x.v >>> s)))
    | _, _ => .next (r.setA reg i none)
  | .shrR a2 sh reg i => match r.getR reg i with
    | some v => .next ((r.setR reg i (some (v >>> amount r a2 sh))).withSt (v % 2 == 1))
    | none => .next r
  | .scl a2 sh (.a reg) i => opA r a2 sh reg i fun v s => Num.rotl v reg.bits s
  | .scl a2 sh (.r reg) i => match r.getR reg i with
    | some v => .next ((r.setR reg i (some (Num.rotl v reg.bits (amount r a2 sh)))).withSt
        (v / 2 ^ (reg.bits - 1) % 2 == 1))
    | none => .next r
  | .scr a2 sh (.a reg) i => match r.getA reg i with
    | none => .next (r.failed.setA reg i none)
    | some v =>
      let r := r.withSt (v % 2 == 1)
      match r.getA a2.toRegA sh with
      | some s => .next (r.setA reg i (some (Num.rotr v reg.bits s)))
      | none => .next (r.setA reg i none)
  | .scr a2 sh (.r reg) i => match r.getR reg i with
    | some v => .next ((r.setR reg i (some (Num.rotr v reg.bits (amount r a2 sh)))).withSt
        (v % 2 == 1))
    | none => .next r
  | .revA reg i => .next (r.setA reg i ((r.getA reg i).map (Num.revBits · reg.bits)))
  | .revR reg i => .next (r.setR reg i ((r.getR reg i).map (Num.revBits · reg.bits)))

end BitwiseOp

/-! ## Byte strings -/

/-- `BytesOp`. Register fields name `s16`, `a8` or `a16` registers as each comment says. -/
inductive BytesOp where
  /-- `s16[reg] := val`; `short` fails: the string ran past the end of a data segment of 65 535
  bytes, which cut it (past a shorter one AluVM's decoder panics). -/
  | put (reg : Nat) (val : Bytes) (short : Bool)
  /-- `s16[dst] := s16[src]`, then `s16[src]` is cleared unless it is `dst`. -/
  | mov (src dst : Nat)
  | swp (reg1 reg2 : Nat)
  /-- Fill `a16[off1] … a16[off2]` (exclusive) with `a8[val]`, creating an empty string first;
  without `extend` a string not longer than the end fails; a start past the end panics. -/
  | fill (reg off1 off2 val : Nat) (extend : Bool)
  /-- `reg[dst] :=` the length. -/
  | len (src : Nat) (reg : RegA) (dst : Nat)
  /-- `a16[dst] :=` occurrences of the byte `a8[byte]`. -/
  | cnt (src byte dst : Nat)
  | eq (reg1 reg2 : Nat)
  /-- The `a16[n]`-th fragment where both strings hold the same bytes: offset and length into
  `a16[off]` and `a16[len]` (`con`). -/
  | con (reg1 reg2 n off len : Nat)
  /-- `a16[0] :=` overlapping occurrences of `s16[reg2]` in `s16[reg1]`; an empty `s16[reg2]`
  panics. -/
  | find (reg1 reg2 : Nat)
  /-- `reg[idx] :=` the little-endian number at offset `a16[off]`; a read past the end keeps the
  bytes it has and fails. -/
  | extr (src : Nat) (reg : RegAR) (idx off : Nat)
  /-- Write a register at offset `a16[off]`: always panics past its operands. -/
  | inj (src : Nat) (reg : RegAR) (idx off : Nat)
  /-- `s16[dst] := s16[src1] ++ s16[src2]`; panics for a nonempty second string. -/
  | join (src1 src2 dst : Nat)
  /-- Not implemented (`todo!`): panics. -/
  | splt (off src dst1 dst2 : Nat)
  /-- Not implemented (`todo!`): panics. -/
  | ins (off src dst : Nat)
  /-- Not implemented (`todo!`): panics. -/
  | del (src dst : Nat)
  | rev (src dst : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace BytesOp

def size : BytesOp → Nat
  | .put .. => 6 | .mov .. | .swp .. | .find .. | .rev .. | .eq .. => 2
  | .fill .. | .con .. | .splt .. | .del .. => 4 | _ => 3

/-- Fill `[o1, o2)` with `b`, zero-padding the string to `o2` first. -/
def fillBytes (s : Bytes) (o1 o2 : Nat) (b : UInt8) : Bytes :=
  let s := s ++ List.replicate (o2 - s.length) 0
  s.zipIdx.map fun (x, i) => if o1 ≤ i && i < o2 then b else x

/-- Drop through the first element not satisfying `p` (`while let Some(p) = next() {}`). -/
def dropThrough (p : Nat × Bool → Bool) : List (Nat × Bool) → List (Nat × Bool)
  | [] => []
  | x :: xs => if p x then dropThrough p xs else xs

/-- `con`: offset and length of the `n`-th run of equal bytes, as its iterator walks them. -/
def conjoint (s1 s2 : Bytes) (n : Nat) : Option (Nat × Nat) :=
  let size := min s1.length s2.length
  let l := ((s1.zip s2).zipIdx.map fun ((a, b), i) => (i, a == b)).dropWhile (!·.2)
  let l := (List.range n).foldl (fun l _ => dropThrough (·.2) (dropThrough (!·.2) l)) l
  match l with
  | [] => none
  | (b, _) :: rest => match rest.dropWhile (·.2) with
    | (e, _) :: _ => some (b, e - b)
    | [] => some (b, size - b)

/-- Overlapping occurrences of a nonempty `pat`. -/
def occurrences (s pat : Bytes) : Nat :=
  ((List.range (s.length + 1 - pat.length)).filter fun i =>
    (s.drop i).take pat.length == pat).length

def eval (r : CoreRegs) : BytesOp → AluStep
  | .put k v short => .next ((r.setS16 k (some v)).withSt (r.st0 && !short))
  | .mov a b => .next ((r.setS16 a none).setS16 b (r.s16 a))
  | .swp a b => .next ((r.setS16 a (r.s16 b)).setS16 b (r.s16 a))
  | .fill k o1 o2 v extend => match r.a16 o1, r.a16 o2, r.a8 v with
    | some x, some y, some b =>
      let s := (r.s16 k).getD []
      let r := r.setS16 k (some s)
      if s.length ≤ y && !extend then .next r.failed
      else if x > y then .panic
      else .next (r.setS16 k (some (fillBytes s x y b.toUInt8)))
    | _, _, _ => .next r.failed
  | .len k reg d => match r.s16 k with
    | some s => if s.length < 2 ^ reg.bits then .next (r.setA reg d (some s.length))
      else .next (r.failed.setA reg d none)
    | none => .next (r.failed.setA reg d none)
  | .cnt k byte d => match r.a8 byte, r.s16 k with
    | some b, some s => .next (r.setA .a16 d (some (s.filter (·.toNat == b)).length))
    | _, _ => .next (r.failed.setA .a16 d none)
  | .eq a b => .next (r.withSt (match r.s16 a, r.s16 b with
    | some x, some y => x == y
    | none, none => true
    | _, _ => false))
  | .con a b n off ln => match r.s16 a, r.s16 b, r.a16 n with
    | some x, some y, some k => match conjoint x y k with
      | some (o, l) => .next ((r.setA .a16 off (some o)).setA .a16 ln (some l))
      | none => .next ((r.failed.setA .a16 off none).setA .a16 ln none)
    | _, _, _ => .next ((r.failed.setA .a16 off none).setA .a16 ln none)
  | .find a b => match r.s16 a, r.s16 b with
    | some x, some y => if y.isEmpty then .panic else .next (r.setA .a16 0 (some (occurrences x y)))
    | _, _ => .next (r.failed.setA .a16 0 none)
  | .extr k reg i o => match r.s16 k, r.a16 o with
    | some s, some off =>
      if off ≥ s.length then .next (r.failed.setAR reg i none)
      else
        let full := off + reg.bytes ≤ s.length
        let v := Bytes.leValue ((s.drop off).take reg.bytes)
        .next ((r.withSt (r.st0 && full)).setAR reg i (some v))
    | _, _ => .next (r.failed.setAR reg i none)
  | .inj k reg i o => match r.s16 k, r.getAR reg i, r.a16 o with
    | some _, some _, some _ => .panic
    | _, _, _ => .next (r.failed.setAR reg i none)
  | .join a b d => match r.s16 a, r.s16 b with
    | some x, some y =>
      if x.length + y.length > Bound.u16 then .next (r.failed.setS16 d none)
      else if !y.isEmpty then .panic
      else .next (r.setS16 d (some x))
    | _, _ => .next (r.failed.setS16 d none)
  | .splt .. | .ins .. | .del .. => .panic
  | .rev a b => match r.s16 a with
    | some s => .next (r.setS16 b (some s.reverse))
    | none => .next (r.failed.setS16 b none)

end BytesOp

/-! ## Digests -/

/-- `DigestOp`, the codes `0x80 … 0x82` the decoder reads (`blake3` is not among them). -/
inductive DigestOp where
  /-- `r160[dst] :=` RIPEMD-160 of `s16[src]`, its bytes reversed. -/
  | ripemd (src dst : Nat)
  | sha256 (src dst : Nat)
  | sha512 (src dst : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace DigestOp

def size (_ : DigestOp) : Nat := 2

/-- An empty string register clears the result and fails. -/
def eval (r : CoreRegs) : DigestOp → AluStep
  | .ripemd k d => hash k .r160 d fun s => (aluDigest "ripemd160" s 20).reverse
  | .sha256 k d => hash k .r256 d fun s => aluDigest "sha256" s 32
  | .sha512 k d => hash k .r512 d fun s => aluDigest "sha512" s 64
where
  hash (k : Nat) (reg : RegR) (d : Nat) (f : Bytes → Bytes) : AluStep :=
    match r.s16 k with
    | some s => .next (r.setR reg d (some (Bytes.leValue (f s))))
    | none => .next (r.failed.setR reg d none)

end DigestOp

end Rgb
