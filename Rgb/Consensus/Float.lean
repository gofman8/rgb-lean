/-!
# Soft floats

The float arithmetic behind AluVM's float registers as rgb-aluvm 0.11.2-rc.2 runs it:
amplify_apfloat 0.3.1 (a port of LLVM APFloat) for the IEEE formats and x87, half 2.7.1's
`bf16` computed through `f32`, and the text Rust writes and reads when a float register is
converted to another width. Values, rounding and status follow the Rust code step by step;
where an `assert!` fails there, the result here is `none`.

* `APF` is APFloat's value: a significand with its integer bit, an unbiased exponent, a
  category and a sign; a normal value is `sig * 2 ^ (exp - (prec - 1))`.
* x87 `from_bits` keeps the low 63 significand bits only: the explicit integer bit is lost,
  an all-ones exponent is always NaN, and a zero fraction is a normal value of significand 0.
* A divisor significand of 0 (an x87 power of two) wraps a `usize` in `sig::div`: the model
  follows a release build.
-/

namespace Rgb

/-! ## Rounding, status and lost fractions -/

/-- APFloat's rounding directions AluVM's `RoundingFlag` selects (`Round`). -/
inductive FRound where
  | towardZero | nearestEven | towardNegative | towardPositive
  deriving DecidableEq, Repr, Inhabited

/-- The direction for the negated value. -/
def FRound.neg : FRound → FRound
  | .towardNegative => .towardPositive | .towardPositive => .towardNegative | r => r

/-! `Status` bits. -/
namespace FStatus
def ok : Nat := 0
def invalidOp : Nat := 1
def divByZero : Nat := 2
def overflow : Nat := 4
def underflow : Nat := 8
def inexact : Nat := 16
end FStatus

/-- Bits of `n` (`omsb`). -/
def omsb (n : Nat) : Nat := if n == 0 then 0 else n.log2 + 1

/-- Trailing zero bits of a `u256`; 256 for zero. -/
def trailingZeros (n : Nat) : Nat := Id.run do
  if n == 0 then return 256
  let mut k := 0
  let mut m := n
  for _ in [0:256] do
    if m % 2 == 1 then break
    m := m / 2
    k := k + 1
  return k

/-- An `i32` saturating operation's result. -/
def sat32 (x : Int) : Int := max (-(2 ^ 31)) (min (2 ^ 31 - 1) x)

/-- The fraction a truncation drops (`Loss`). -/
inductive Loss where
  | zero | lessHalf | half | moreHalf
  deriving DecidableEq, Repr, Inhabited

namespace Loss

/-- `combine`: a nonzero less significant part lifts zero to below half and half to above. -/
def combine (more less : Loss) : Loss :=
  if less == .zero then more else
  match more with
  | .zero => .lessHalf
  | .half => .moreHalf
  | l => l

/-- `through_truncation` of the low `bits` bits of `sig`. -/
def trunc (sig bits : Nat) : Loss :=
  if bits == 0 then .zero
  else if omsb sig < bits then (if sig == 0 then .zero else .lessHalf)
  else
    let half := (sig >>> (bits - 1)) % 2 == 1
    let rest := sig % 2 ^ (bits - 1) != 0
    if half then (if rest then .moreHalf else .half) else (if rest then .lessHalf else .zero)

/-- `lost_fraction`: twice a remainder against its divisor. -/
def ofRem (twoRem d : Nat) : Loss :=
  if twoRem > d then .moreHalf else if twoRem == d then .half
  else if twoRem == 0 then .zero else .lessHalf

/-- The loss of a subtraction, whose borrow inverts it. -/
def flip : Loss → Loss
  | .lessHalf => .moreHalf | .moreHalf => .lessHalf | l => l

end Loss

/-! ## Values and formats -/

/-- `Category`. -/
inductive FCat where
  | inf | nan | normal | zero
  deriving DecidableEq, Repr, Inhabited

/-- An APFloat value (`IeeeFloat`). -/
structure APF where
  sig : Nat := 0
  exp : Int := 0
  cat : FCat := .zero
  sign : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A format (`Semantics`): its bits, precision with the integer bit and largest exponent;
`explicitBit` for x87, which stores the integer bit. -/
structure FSem where
  bits : Nat
  prec : Nat
  maxExp : Nat
  explicitBit : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Rust's order of `bool`. -/
def boolCmp : Bool → Bool → Ordering
  | false, true => .lt | true, false => .gt | _, _ => .eq

/-- `PartialOrd for IeeeFloat`: none with a NaN; normal values by exponent, then significand. -/
def APF.pcmp (x y : APF) : Option Ordering :=
  match x.cat, y.cat with
  | .nan, _ | _, .nan => none
  | .inf, .inf => some (boolCmp (!x.sign) (!y.sign))
  | .zero, .zero => some .eq
  | .inf, _ | .normal, .zero => some (boolCmp (!x.sign) x.sign)
  | _, .inf | .zero, .normal => some (boolCmp y.sign (!y.sign))
  | .normal, .normal =>
    let o := boolCmp (!x.sign) (!y.sign)
    if o != .eq then some o else
    let a := (compare x.exp y.exp).then (compare x.sig y.sig)
    some (if x.sign then a.swap else a)

/-- `round_away_from_zero` for a nonzero loss; `bit` is the lowest kept bit. -/
def roundAway (r : FRound) (x : APF) (loss : Loss) (bit : Nat) : Bool :=
  match r with
  | .nearestEven =>
    loss == .moreHalf || (loss == .half && x.cat != .zero && (x.sig >>> bit) % 2 == 1)
  | .towardZero => false
  | .towardPositive => !x.sign
  | .towardNegative => x.sign

/-- `sig::add_or_sub` on two normal values: the significand, exponent, sign and loss of the
sum; none where a subtraction leaves a borrow. -/
def addOrSub (a b : APF) : Option (Nat × Int × Bool × Loss) :=
  let bits := a.exp - b.exp
  if a.sign != b.sign then
    let (aSig, aExp, bSig, rev, loss) :=
      if bits == 0 then (a.sig, a.exp, b.sig, decide (a.sig < b.sig), Loss.zero)
      else if bits > 0 then
        let k := (bits - 1).toNat
        (a.sig * 2, a.exp - 1, b.sig >>> k, false, Loss.trunc b.sig k)
      else
        let k := (-bits - 1).toNat
        (a.sig >>> k, a.exp + k, b.sig * 2, true, Loss.trunc a.sig k)
    let borrow := if loss == .zero then 0 else 1
    if rev then
      if bSig < aSig + borrow then none else some (bSig - aSig - borrow, aExp, !a.sign, loss.flip)
    else
      if aSig < bSig + borrow then none else some (aSig - bSig - borrow, aExp, a.sign, loss.flip)
  else if bits > 0 then
    some (a.sig + (b.sig >>> bits.toNat), a.exp, a.sign, Loss.trunc b.sig bits.toNat)
  else
    let k := (-bits).toNat
    some ((a.sig >>> k) + b.sig, a.exp + k, a.sign, Loss.trunc a.sig k)

/-- `sig::div` of significands at exponent `exp` in precision `p`: quotient, exponent, loss;
none where the doubled dividend stays below the divisor. -/
def divSig (p n0 d0 : Nat) (exp : Int) : Option (Nat × Int × Loss) :=
  let b1 := p - omsb d0
  let d := d0 <<< b1
  let b2 := p - omsb n0
  let n := n0 <<< b2
  let exp := exp + b1 - b2
  if d != 0 && d == 2 ^ (p - 1) then some (n, exp, .zero) else
  let (n, exp) := if n < d then (n * 2, exp - 1) else (n, exp)
  if n < d then none
  -- a zero divisor: `usize` wrapping takes the long division, every quotient bit set
  else if d == 0 then some (2 ^ p - 1, exp, if n == 0 then .half else .moreHalf)
  else
    let num := n * 2 ^ (p - 1)
    some (num / d, exp, Loss.ofRem (2 * (num % d)) d)

namespace FSem

def half : FSem := ⟨16, 11, 15, false⟩
def single : FSem := ⟨32, 24, 127, false⟩
def double : FSem := ⟨64, 53, 1023, false⟩
def x87 : FSem := ⟨80, 64, 16383, true⟩
def quad : FSem := ⟨128, 113, 16383, false⟩
def oct : FSem := ⟨256, 237, 262143, false⟩

def minExp (s : FSem) : Int := 1 - (s.maxExp : Int)
def inf (s : FSem) : APF := { exp := s.maxExp + 1, cat := .inf }
def nan (s : FSem) : APF := { sig := 2 ^ (s.prec - 2), exp := s.maxExp + 1, cat := .nan }
def largest (s : FSem) : APF := { sig := 2 ^ s.prec - 1, exp := s.maxExp, cat := .normal }
/-- Significand bits stored below the exponent. -/
def fracBits (s : FSem) : Nat := if s.explicitBit then s.prec else s.prec - 1

/-- `from_bits`. -/
def fromBits (s : FSem) (b : Nat) : APF :=
  let sign := (b >>> (s.bits - 1)) % 2 == 1
  let biased := (b % 2 ^ (s.bits - 1)) >>> s.fracBits
  let sig := b % 2 ^ (s.prec - 1)
  let exp : Int := (biased : Int) - (s.maxExp : Int)
  if exp == s.minExp - 1 && sig == 0 then { sig, exp, sign }
  -- x87 compares with the integer bit its mask dropped: never infinite
  else if exp == s.maxExp + 1 then
    if sig == 0 && !s.explicitBit then { sig, exp, sign, cat := .inf }
    else { sig, exp, sign, cat := .nan }
  else if exp == s.minExp - 1 then { sig, exp := s.minExp, sign, cat := .normal }
  else if s.explicitBit then { sig, exp, sign, cat := .normal }
  else { sig := sig + 2 ^ (s.prec - 1), exp, sign, cat := .normal }

/-- `to_bits`. -/
def toBits (s : FSem) (x : APF) : Nat :=
  let intBit := (x.sig >>> (s.prec - 1)) % 2 == 1
  let frac := x.sig % 2 ^ s.fracBits
  let (exp, frac) : Int × Nat := match x.cat with
    | .normal => (if x.exp == s.minExp && !intBit then s.minExp - 1 else x.exp, frac)
    | .zero => (s.minExp - 1, 0)
    | .inf => (s.maxExp + 1, if s.explicitBit then 2 ^ (s.prec - 1) else 0)
    | .nan => (s.maxExp + 1, frac)
  (if x.sign then 2 ^ (s.bits - 1) else 0) + (exp + s.maxExp).toNat * 2 ^ s.fracBits + frac

/-- `overflow_result`: up or to nearest overflows to infinity, otherwise the largest value
with `INEXACT` alone. -/
def overflowResult (s : FSem) : FRound → Nat × APF
  | .nearestEven | .towardPositive => (FStatus.overflow + FStatus.inexact, s.inf)
  | .towardNegative | .towardZero => (FStatus.inexact, s.largest)

/-- `normalize`: round a normal value, `loss` already lost below its significand. -/
def normalize (s : FSem) (r : FRound) (loss : Loss) (x : APF) : Option (Nat × APF) := do
  if x.cat != .normal then return (FStatus.ok, x)
  let mut x := x
  let mut loss := loss
  let mut om := omsb x.sig
  if om > 0 then
    let fin : Int := x.exp + om - s.prec
    if fin > s.maxExp then
      let (st, v) := s.overflowResult (if x.sign then r.neg else r)
      return (st, { v with sign := x.sign })
    let fin := max fin s.minExp
    if fin < x.exp then
      -- `assert_eq!(loss, Loss::ExactlyZero)`
      if loss != .zero then none
      return (FStatus.ok, { x with sig := x.sig <<< (x.exp - fin).toNat, exp := fin })
    if fin > x.exp then
      let k := (fin - x.exp).toNat
      loss := (Loss.trunc x.sig k).combine loss
      x := { x with sig := x.sig >>> k, exp := fin }
      om := om - k
  if loss == .zero then
    return (FStatus.ok, if om == 0 then { x with cat := .zero } else x)
  if roundAway r x loss 0 then
    if om == 0 then x := { x with exp := s.minExp }
    x := { x with sig := x.sig + 1 }
    om := omsb x.sig
    if om == s.prec + 1 then
      if x.exp == s.maxExp then
        return (FStatus.overflow + FStatus.inexact, { x with cat := .inf })
      return (FStatus.inexact, { x with sig := x.sig >>> 1, exp := x.exp + 1 })
  if om == s.prec then return (FStatus.inexact, x)
  if om > s.prec then none
  return (FStatus.underflow + FStatus.inexact, if om == 0 then { x with cat := .zero } else x)

/-- `add_r`; `sub_r` adds the negated value. -/
def addR (s : FSem) (r : FRound) (x y : APF) : Option (Nat × APF) := do
  let (st, z) ← match x.cat, y.cat with
    | .inf, .inf => pure (if x.sign != y.sign then (FStatus.invalidOp, s.nan) else (FStatus.ok, x))
    | _, .zero | .nan, _ | .inf, .normal => pure (FStatus.ok, x)
    | .zero, _ | _, .nan | _, .inf => pure (FStatus.ok, y)
    | .normal, .normal => do
      let (sig, exp, sign, loss) ← addOrSub x y
      let (st, z) ← s.normalize r loss { x with sig, exp, sign }
      -- `assert!(self.category != Category::Zero || loss == Loss::ExactlyZero)`
      if z.cat == .zero && loss != .zero then none
      pure (st, z)
  if z.cat == .zero && (y.cat != .zero || z.sign != y.sign) then
    return (st, { z with sign := r == .towardNegative })
  return (st, z)

def subR (s : FSem) (r : FRound) (x y : APF) : Option (Nat × APF) :=
  s.addR r x { y with sign := !y.sign }

/-- `mul_r`. -/
def mulR (s : FSem) (r : FRound) (x y : APF) : Option (Nat × APF) :=
  let sign := x.sign != y.sign
  match x.cat, y.cat with
  | .nan, _ => some (FStatus.ok, { x with sign := false })
  | _, .nan => some (FStatus.ok, { x with sign := false, cat := .nan, sig := y.sig })
  | .zero, .inf | .inf, .zero => some (FStatus.invalidOp, s.nan)
  | _, .inf | .inf, _ => some (FStatus.ok, { x with sign, cat := .inf })
  | .zero, _ | _, .zero => some (FStatus.ok, { x with sign, cat := .zero })
  | .normal, .normal => do
    let prod := x.sig * y.sig
    let exp := x.exp + y.exp + 2 - (s.prec + 1 : Nat)
    let om := omsb prod
    let (sig, exp, loss) := if om ≤ s.prec then (prod, exp, Loss.zero)
      else (prod >>> (om - s.prec), exp + (om - s.prec : Nat), Loss.trunc prod (om - s.prec))
    let (st, z) ← s.normalize r loss { x with sign, sig, exp }
    pure (if loss != .zero then st ||| FStatus.inexact else st, z)

/-- `div_r`. -/
def divR (s : FSem) (r : FRound) (x y : APF) : Option (Nat × APF) :=
  let sign := x.sign != y.sign
  match x.cat, y.cat with
  | .nan, _ => some (FStatus.ok, { x with sign := false })
  | _, .nan => some (FStatus.ok, { x with cat := .nan, sig := y.sig, sign := false })
  | .inf, .inf | .zero, .zero => some (FStatus.invalidOp, s.nan)
  | .inf, _ | .zero, _ => some (FStatus.ok, { x with sign })
  | .normal, .inf => some (FStatus.ok, { x with sign, cat := .zero })
  | .normal, .zero => some (FStatus.divByZero, { x with sign, cat := .inf })
  | .normal, .normal => do
    let (q, exp, loss) ← divSig s.prec x.sig y.sig (x.exp - y.exp)
    let (st, z) ← s.normalize r loss { x with sign, sig := q, exp }
    pure (if loss != .zero then st ||| FStatus.inexact else st, z)

/-- `to_u256_r` toward zero into `width` bits: status and value. -/
def toU (s : FSem) (x : APF) (width : Nat) : Nat × Nat :=
  let over := if x.sign then 0 else 2 ^ width - 1
  match x.cat with
  | .nan => (FStatus.invalidOp, 0)
  | .inf => (FStatus.invalidOp, over)
  | .zero => (FStatus.ok, 0)
  | .normal =>
    let bits := x.exp.toNat + 1
    if x.exp ≥ 0 && bits > width then (FStatus.invalidOp, over) else
    let (v, cut) :=
      if x.exp < 0 then (0, s.prec - 1 + x.exp.natAbs)
      else if bits < s.prec then (x.sig >>> (s.prec - bits), s.prec - bits)
      else (x.sig <<< (bits - s.prec), 0)
    if v > over then (FStatus.invalidOp, over)
    else if Loss.trunc x.sig cut == .zero then (FStatus.ok, v) else (FStatus.inexact, v)

/-- `to_i256(256)`: toward zero; out of range is `INVALID_OP` with the nearest bound. -/
def toI256 (s : FSem) (x : APF) : Nat × Int :=
  if x.sign then
    let (st, v) := s.toU { x with sign := false } 256
    if v > 2 ^ 255 then (FStatus.invalidOp, -(2 ^ 255)) else (st, -(v : Int))
  else
    let (st, v) := s.toU x 255
    (st, v)

/-! ### Text -/

/-- Decimal digits, most significant first, as text. -/
def digitText (ds : List Nat) : String := String.ofList (ds.map fun d => Char.ofNat (48 + d))

/-- Keep `prec` digits (most significant first) of `ds`, the last at `10 ^ exp`: below a 5
truncates, otherwise adds one; trailing zeros or carried nines leave. -/
def roundDigits (ds : List Nat) (prec : Nat) (exp : Int) : List Nat × Int :=
  if ds.length ≤ prec then (ds, exp) else
  let kept := ds.take prec
  let dropped := ds.length - prec
  if ds.getD prec 0 < 5 then
    let z := (kept.reverse.takeWhile (· == 0)).length
    (kept.take (kept.length - z), exp + dropped + z)
  else
    let n9 := (kept.reverse.takeWhile (· == 9)).length
    let rest := kept.take (kept.length - n9)
    match rest.getLast? with
    | none => ([1], exp + dropped + n9)
    | some d => (rest.dropLast ++ [d + 1], exp + dropped + n9)

/-- `Display` with its default width 3 and precision `2 + prec * 59 / 196`; none where it
panics (a normal value of significand 0 leaves no digit). -/
def display (s : FSem) (x : APF) : Option String :=
  let sgn := if x.sign then "-" else ""
  match x.cat with
  | .inf => some (sgn ++ (if x.sign then "Inf" else "+Inf"))
  | .nan => some "NaN"
  | .zero => some (sgn ++ "0")
  | .normal => do
    if x.sig == 0 then none
    let prec := 2 + s.prec * 59 / 196
    let tz := trailingZeros x.sig
    let e : Int := x.exp - (s.prec - 1 : Nat) + tz
    let sig := x.sig >>> tz
    let (sig, exp) : Nat × Int :=
      if e ≥ 0 then (sig <<< e.toNat, 0) else (sig * 5 ^ e.natAbs, e)
    -- digits dropped from the bottom before rounding (`discard_digits`)
    let discard := (omsb sig - (prec * 196 + 58) / 59) * 59 / 196
    let sig := sig / 10 ^ discard
    if sig == 0 then none
    let ds := (Nat.toDigits 10 sig).map fun c => c.toNat - 48
    let z := (ds.reverse.takeWhile (· == 0)).length
    let (ds, exp) := roundDigits (ds.take (ds.length - z)) prec (exp + discard + z)
    let n := ds.length
    let sci := if exp ≥ 0 then exp > 3 || n + exp.toNat > prec
      else exp + (n - 1 : Nat) < 0 && -(exp + (n - 1 : Nat)) > 3
    if sci then
      let e := exp + (n - 1 : Nat)
      let frac := if n == 1 then "0" else digitText (ds.drop 1)
      return sgn ++ digitText (ds.take 1) ++ "." ++ frac ++ "E" ++
        (if e ≥ 0 then "+" else "-") ++ toString e.natAbs
    if exp ≥ 0 then return sgn ++ digitText ds ++ String.ofList (List.replicate exp.toNat '0')
    let unit := exp.natAbs
    if unit < n then
      return sgn ++ digitText (ds.take (n - unit)) ++ "." ++ digitText (ds.drop (n - unit))
    return sgn ++ "0." ++ String.ofList (List.replicate (unit - n) '0') ++ digitText ds

/-- `d * 10 ^ e` rounded into the format. -/
def ofDecimal (s : FSem) (r : FRound) (d : Nat) (e : Int) : Option APF :=
  if e ≥ 0 then
    (s.normalize r .zero { sig := d * 10 ^ e.toNat, exp := (s.prec - 1 : Nat), cat := .normal }).map
      (·.2)
  else
    let den := 10 ^ e.natAbs
    let t := s.prec + 2 + omsb den
    let num := d * 2 ^ t
    let x : APF := { sig := num / den, exp := (s.prec - 1 : Int) - t, cat := .normal }
    (s.normalize r (Loss.ofRem (2 * (num % den)) den) x).map (·.2)

/-- The value of decimal digit characters. -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

/-- `from_decimal_string` ties to even; status dropped. -/
def parseDecimal (s : FSem) (cs : List Char) : Option APF := do
  let n := cs.length
  let mut any := false
  let mut decExp : Int := 0
  let mut first : Option Nat := none
  let mut last := 0
  let mut dot := n
  for (c, p) in cs.zipIdx do
    if c == '.' then
      if dot != n then none
      dot := p
    else if c.isDigit then
      any := true
      if c != '0' then
        if first.isNone then first := some p
        last := p
    else if c == 'e' || c == 'E' then
      if !any then none
      if dot == n then dot := p
      let rest := cs.drop (p + 1)
      let minus := rest.head? == some '-'
      let rest := if minus || rest.head? == some '+' then rest.drop 1 else rest
      any := false
      for c in rest do
        if !c.isDigit then none
        any := true
        decExp := sat32 (sat32 (decExp * 10) + (c.toNat - 48 : Nat))
      if !any then none
      if minus then decExp := -decExp
      break
    else none
  if !any then none
  let some fst := first | return {}
  let dExp := if dot > last then sat32 (decExp + (dot - last - 1 : Nat))
    else sat32 (decExp - (last - dot : Nat))
  let sigDigits := last - fst + 1 - (if dot > fst && dot < last then 1 else 0)
  let normExp := sat32 (dExp + ((sigDigits : Int) - 1))
  if sat32 (sat32 (normExp - 1) * 42039) ≥ 12655 * (s.maxExp : Int) then return s.inf
  if sat32 (sat32 (normExp + 1) * 28738) ≤ 8651 * (s.minExp - s.prec) then return {}
  let d := digitsVal ((cs.drop fst).take (last + 1 - fst) |>.filter (· != '.'))
  s.ofDecimal .nearestEven d dExp

/-- `FromStr` (`from_str_r` ties to even, status dropped) of the text a `Display` writes;
hexadecimal text is not reached and is refused. -/
def parse (s : FSem) (str : String) : Option APF :=
  if str.isEmpty then none
  else if str == "inf" || str == "INFINITY" then some s.inf
  else if str == "-inf" || str == "-INFINITY" then some { s.inf with sign := true }
  else if str == "nan" || str == "NaN" then some s.nan
  else if str == "-nan" || str == "-NaN" then some { s.nan with sign := true }
  else
    let cs := str.toList
    let (minus, cs) := match cs with
      | '-' :: t => (true, t) | '+' :: t => (false, t) | _ => (false, cs)
    if cs.isEmpty || cs.take 2 == ['0', 'x'] || cs.take 2 == ['0', 'X'] then none
    else (s.parseDecimal cs).map fun v => if minus then { v with sign := !v.sign } else v

end FSem

/-! ## `bf16` and `f32` -/

/-- `f32_to_bf16`: ties to even on the top half; a NaN keeps its top bits, quieted. -/
def bf16OfF32 (x : Nat) : Nat :=
  if x % 2 ^ 31 > 0x7F800000 then (x >>> 16) ||| 0x40
  else if x &&& 0x8000 != 0 && x &&& 0x17FFF != 0 then (x >>> 16) + 1 else x >>> 16

/-- `round_up`: add one to the last digit; all nines give `1` then zeros, one digit longer. -/
def roundUpDigits (ds : List Nat) : List Nat × Bool :=
  let n9 := (ds.reverse.takeWhile (· == 9)).length
  let rest := ds.take (ds.length - n9)
  match rest.getLast? with
  | some d => (rest.dropLast ++ [d + 1] ++ List.replicate n9 0, false)
  | none => (1 :: List.replicate ds.length 0, true)

/-- Rust's `format_shortest` (Dragon4 as `flt2dec` runs it) of `mant * 2 ^ exp`, whose
rounding range reaches `minus` below and `plus` above in units of `2 ^ exp`: the digits and
`k`, the value being `0.d₁d₂… * 10 ^ k`. -/
def shortestDigits (mant minus plus : Nat) (exp : Int) (incl : Bool) : List Nat × Int :=
  Id.run do
  let p2 := 2 ^ exp.natAbs
  let (m, mi, pl, sc) :=
    if exp < 0 then (mant, minus, plus, p2) else (mant * p2, minus * p2, plus * p2, 1)
  -- `a.cmp(&b) < rounding`
  let below := fun (a b : Nat) => if incl then a ≤ b else a < b
  -- the smallest `k` the top of the range does not pass (`scale < mant + plus` fails)
  let mut k : Int := -50
  for _ in [0:100] do
    let past :=
      if k ≥ 0 then below (sc * 10 ^ k.toNat) (m + pl) else below sc ((m + pl) * 10 ^ k.natAbs)
    if past then k := k + 1 else break
  let t := if k ≥ 0 then 10 else 10 ^ (k.natAbs + 1)
  let sc := if k ≥ 0 then sc * 10 ^ k.toNat else sc
  let mut m := m * t
  let mut mi := mi * t
  let mut pl := pl * t
  let mut ds : Array Nat := #[]
  let mut down := false
  let mut up := false
  for _ in [0:40] do
    ds := ds.push (m / sc)
    m := m % sc
    down := below m mi
    up := below sc (m + pl)
    if down || up then break
    m := m * 10
    mi := mi * 10
    pl := pl * 10
  if up && (!down || 2 * m ≥ sc) then
    let (ds', longer) := roundUpDigits ds.toList
    return (ds', if longer then k + 1 else k)
  return (ds.toList, k)

/-- Rust's `Display` of an `f32` (`{}`): the shortest digits that read back, no exponent. -/
def f32Display (b : Nat) : String :=
  let e := (b >>> 23) % 256
  let f := b % 2 ^ 23
  let sgn := if (b >>> 31) % 2 == 1 then "-" else ""
  if e == 255 then (if f == 0 then sgn ++ "inf" else "NaN")
  else if e == 0 && f == 0 then sgn ++ "0"
  else
    -- `decode`: subnormals keep the exponent with a doubled significand
    let (mant, exp) : Nat × Int := if e == 0 then (f * 2, -150) else (f + 2 ^ 23, (e : Int) - 150)
    let (mant, minus, plus, exp) : Nat × Nat × Nat × Int :=
      if e == 0 then (mant, 1, 1, exp)
      else if mant == 2 ^ 23 then (mant * 4, 1, 2, exp - 2)
      else (mant * 2, 1, 1, exp - 1)
    let (ds, k) := shortestDigits mant minus plus exp (f % 2 == 0)
    let n := ds.length
    let body :=
      if k ≤ 0 then "0." ++ String.ofList (List.replicate k.natAbs '0') ++ FSem.digitText ds
      else if k.toNat < n then
        FSem.digitText (ds.take k.toNat) ++ "." ++ FSem.digitText (ds.drop k.toNat)
      else FSem.digitText ds ++ String.ofList (List.replicate (k.toNat - n) '0')
    sgn ++ body

/-- Rust's `f32::from_str`: a sign, then `inf`, `infinity` or `nan` in any case, or digits
with an optional dot and exponent; ties to even. The `f32` bits. -/
def f32Parse (str : String) : Option Nat := do
  let (neg, cs) := match str.toList with
    | '-' :: t => (true, t) | '+' :: t => (false, t) | cs => (false, cs)
  let low := String.ofList (cs.map Char.toLower)
  let v ← if low == "inf" || low == "infinity" then pure FSem.single.inf
    else if low == "nan" then pure FSem.single.nan
    else do
      let int := cs.takeWhile Char.isDigit
      let rest := cs.drop int.length
      let (frac, rest) := match rest with
        | '.' :: t => (t.takeWhile Char.isDigit, t.drop (t.takeWhile Char.isDigit).length)
        | _ => ([], rest)
      if int.isEmpty && frac.isEmpty then none
      let e : Int ← match rest with
        | [] => pure 0
        | c :: t =>
          if c != 'e' && c != 'E' then none
          else
            let (en, t) := match t with
              | '-' :: u => (true, u) | '+' :: u => (false, u) | u => (false, u)
            if t.isEmpty || !t.all Char.isDigit then none
            else pure (if en then -(FSem.digitsVal t : Int) else FSem.digitsVal t)
      let d := FSem.digitsVal (int ++ frac)
      if d == 0 then pure {} else FSem.single.ofDecimal .nearestEven d (e - frac.length)
  return FSem.single.toBits (if neg then { v with sign := !v.sign } else v)

/-! ## AluVM's float registers -/

/-- Float register widths (`RegF`). -/
inductive RegF where
  | f16b | f16 | f32 | f64 | f80 | f128 | f256 | f512
  deriving DecidableEq, Repr, Inhabited

/-- The float operations of `ArithmeticOp`. -/
inductive FOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr, Inhabited

def FOp.run (o : FOp) (s : FSem) (r : FRound) (x y : APF) : Option (Nat × APF) :=
  match o with
  | .add => s.addR r x y | .sub => s.subR r x y | .mul => s.mulR r x y | .div => s.divR r x y

namespace RegF

def ord : RegF → Nat
  | .f16b => 0 | .f16 => 1 | .f32 => 2 | .f64 => 3 | .f80 => 4 | .f128 => 5 | .f256 => 6
  | .f512 => 7

def bytes : RegF → Nat
  | .f16b | .f16 => 2 | .f32 => 4 | .f64 => 8 | .f80 => 10 | .f128 => 16 | .f256 => 32
  | .f512 => 64

def bits (b : RegF) : Nat := 8 * b.bytes

/-- The APFloat format; `f16b` is half's `bf16` and `f512` holds a plain `u512`. -/
def sem? : RegF → Option FSem
  | .f16 => some .half | .f32 => some .single | .f64 => some .double | .f80 => some .x87
  | .f128 => some .quad | .f256 => some .oct | .f16b | .f512 => none

/-- `significand_pos().end`: the exponent's lowest bit, which rounding comparisons flip. -/
def sigEnd : RegF → Nat
  | .f16b => 7 | .f16 => 10 | .f32 => 23 | .f64 => 52 | .f80 => 64 | .f128 => 112
  | .f256 => 236 | .f512 => 0

/-- `MaybeNumber::from` an APFloat value: a NaN is nothing, either zero is +0. -/
def ofApf (s : FSem) (x : APF) : Option Nat :=
  match x.cat with | .nan => none | .zero => some 0 | _ => some (s.toBits x)

/-- `get_n` of the bits `set_n` stored: the value `from_bits` made, as `MaybeNumber::from`
reads it; an `f512` reads as an unsigned integer. -/
def read (reg : RegF) (raw : Nat) : Option Nat :=
  match reg.sem? with
  | some s => ofApf s (s.fromBits raw)
  | none =>
    if reg == .f512 then some raw
    else if raw % 2 ^ 15 > 0x7F80 then none else if raw % 2 ^ 15 == 0 then some 0 else some raw

/-- `float_add` … `float_div` of two read values: none where it panics (an `f512` integer),
else the result read back, nothing for a NaN or a status other than `OK` or `INEXACT`. A bf16
computes in `f32` and rounds to bf16, both to nearest even, whatever `r` says. -/
def arith (reg : RegF) (o : FOp) (r : FRound) (a b : Nat) : Option (Option Nat) :=
  match reg.sem? with
  | some s => do
    let (st, z) ← o.run s r (s.fromBits a) (s.fromBits b)
    pure (if st == FStatus.ok || st == FStatus.inexact then ofApf s z else none)
  | none =>
    if reg == .f512 then none else do
    let s := FSem.single
    let (_, z) ← o.run s .nearestEven (s.fromBits (a <<< 16)) (s.fromBits (b <<< 16))
    pure (RegF.f16b.read (bf16OfF32 (s.toBits z)))

/-- `Ord for Number` (exact) or `rounding_cmp` of two read values; none where it panics (an
exact `f256` order). Rounding flips bit `sigEnd` of both and orders them as integers. -/
def order (reg : RegF) (rounding : Bool) (a b : Nat) : Option Ordering :=
  if reg == .f512 then some (compare a b)
  else if rounding then some (compare (a ^^^ 2 ^ reg.sigEnd) (b ^^^ 2 ^ reg.sigEnd))
  else match reg.sem? with
    | some s => if reg == .f256 then none else (s.fromBits a).pcmp (s.fromBits b)
    | none => (FSem.single.fromBits (a <<< 16)).pcmp (FSem.single.fromBits (b <<< 16))

/-- `to_string` of a read value (a bf16 through `f32`); none where it panics. -/
def text (reg : RegF) (a : Nat) : Option String :=
  match reg.sem? with
  | some s => s.display (s.fromBits a)
  | none => some (f32Display (a <<< 16))

/-- `cnv` of a read value into another float register: the value stored and `st0`; none where
it panics (an `f256` or `f512` either side, text the target refuses or reads as NaN). The same
width copies; otherwise the target reads the source's text, to nearest even, `st0` false. -/
def cnv (src dst : RegF) (a : Nat) : Option (Nat × Bool) :=
  if src == .f512 || dst == .f512 then none
  else if src == dst then some (a, true)
  else if src == .f256 || dst == .f256 then none
  else do
    let t ← src.text a
    let v ← match dst.sem? with
      | some s => (s.parse t).bind (ofApf s)
      | none => (f32Parse t).bind fun f => RegF.f16b.read (bf16OfF32 f)
    pure (v, false)

/-- `cnv` of a read value into an integer register of `bytes` bytes: the low bytes of
`to_i256(256)` (toward zero), `st0` when exact and in range; an `f512` integer copies as
`cpy` does; none where it panics (bf16). -/
def toInt (src : RegF) (a bytes : Nat) : Option (Nat × Bool) :=
  match src.sem? with
  | some s =>
    let (st, v) := s.toI256 (s.fromBits a)
    some ((v % 2 ^ 256).toNat % 2 ^ (8 * bytes), st == FStatus.ok)
  | none => if src == .f512 then some (a % 2 ^ (8 * bytes), omsb a ≤ 8 * bytes) else none

/-- `neg` of a read value: a positive value takes the sign bit, any other loses it; an `f512`
integer is unsigned and gives nothing. -/
def neg (reg : RegF) (a : Nat) : Option Nat :=
  if reg == .f512 then none else
  let sb := 2 ^ (reg.bits - 1)
  some (if a % sb != 0 && a < sb then a + sb else a % sb)

/-- `abs` of a read value: the sign bit cleared; an `f512` integer is kept. -/
def abs (reg : RegF) (a : Nat) : Option Nat :=
  if reg == .f512 then some a else some (a % 2 ^ (reg.bits - 1))

end RegF

end Rgb
