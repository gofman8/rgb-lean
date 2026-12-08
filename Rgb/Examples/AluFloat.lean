import Rgb.Examples.AluVm

/-!
# AluVM float scenarios

The soft floats behind AluVM's float registers (amplify_apfloat's own `to_string` and
`from_decimal_string` cases, rgb-aluvm's own float and bf16 arithmetic cases), the edge cases of
rounding, overflow, underflow, NaN and signed zeros, the x87 format as its `from_bits` reads it,
and the conversions between widths through decimal text; the float instructions in runs of the
VM, and a custom schema whose routine bounds a transfer's outputs with float arithmetic.
-/

namespace Rgb.Examples.AluFloatScenarios

open Rgb Rgb.Schemas Rgb.Examples.SchemaScenarios Rgb.Examples.AluVmScenarios

/-! ## Formats -/

/-- `Display` of double bits. -/
def show64 (b : Nat) : Option String := FSem.double.display (FSem.double.fromBits b)
/-- `FromStr` of a double, as bits. -/
def dbl (t : String) : Option Nat := (FSem.double.parse t).map FSem.double.toBits

-- a denormal keeps the smallest exponent without the integer bit; the top exponent is
-- infinity or NaN; bits read back unchanged
#guard FSem.single.fromBits 0x00000001 == { sig := 1, exp := -126, cat := .normal }
#guard FSem.single.toBits (FSem.single.fromBits 0x80400000) == 0x80400000
#guard (FSem.half.fromBits 0x7C00).cat == .inf && (FSem.half.fromBits 0x7C01).cat == .nan
-- x87 drops the explicit integer bit: 1.0 is a normal value of significand 0 and writes back
-- without it; its infinity is a NaN
#guard FSem.x87.fromBits 0x3FFF8000000000000000 == { sig := 0, exp := 0, cat := .normal }
#guard FSem.x87.toBits (FSem.x87.fromBits 0x3FFF8000000000000000) == 0x3FFF0000000000000000
#guard (FSem.x87.fromBits 0x7FFF8000000000000000).cat == .nan

-- `to_string` with the default width and precision (amplify's cases)
#guard show64 0x4024000000000000 == some "10"
#guard show64 0x3FE921FB54442D18 == some "0.78539816339744828"
#guard show64 0x0000000000000001 == some "4.9406564584124654E-324"
#guard show64 0x408B49779A6B50B1 == some "873.18340000000001"
#guard show64 0x7FEFFFFFFFFFFFFF == some "1.7976931348623157E+308"
-- infinities carry a sign, a zero is `0`; half keeps five digits; an x87 value of
-- significand 0 leaves no digit and panics
#guard show64 0x7FF0000000000000 == some "+Inf" && show64 0xFFF0000000000000 == some "-Inf"
#guard show64 0x8000000000000000 == some "-0"
#guard FSem.half.display (FSem.half.fromBits 0x3C01) == some "1.001"
#guard FSem.x87.display (FSem.x87.fromBits 0x3FFF8000000000000000) == none

-- `from_decimal_string` (amplify's cases): ties to even, exponents far out of range overflow
-- or vanish with the sign kept
#guard dbl "1" == some 0x3FF0000000000000 && dbl "-1.5" == some 0xBFF8000000000000
#guard dbl "2.e2" == some 0x4069000000000000 && dbl "1.25e-12" == some 0x3D75FD7FE1796495
#guard dbl "002.05000e+12" == some 0x427DD4D859400000 && dbl "2.71828" == some 0x4005BF0995AAF790
#guard dbl "99e99999" == some 0x7FF0000000000000 && dbl "-99e99999" == some 0xFFF0000000000000
#guard dbl "1e-99999" == some 0 && dbl "-1e-99999" == some 0x8000000000000000
-- `inf` parses, `Display`'s own `+Inf` does not; two dots are refused
#guard dbl "inf" == some 0x7FF0000000000000 && dbl "+Inf" == none && dbl "1.2.3" == none

-- Rust's shortest `f32` text of bf16 values, without an exponent
#guard f32Display (0x3DCD <<< 16) == "0.100097656" && f32Display (0x3F80 <<< 16) == "1"
#guard f32Display (0x7F7F <<< 16) == "338953140000000000000000000000000000000"
#guard f32Display (0x0001 <<< 16) == "0.000000000000000000000000000000000000000091835"
#guard f32Display (0xFF80 <<< 16) == "-inf" && f32Display (0x8000 <<< 16) == "-0"
-- `f32::from_str` reads `Display`'s text, `+Inf` included
#guard f32Parse "0.100000001" == some 0x3DCCCCCD && f32Parse "+Inf" == some 0x7F800000
#guard f32Parse "1.0E+39" == some 0x7F800000 && f32Parse "x" == none

/-! ## Arithmetic -/

/-- An AluVM float operation on read values: none where it panics, else the stored value. -/
def op (reg : RegF) (o : FOp) (r : FRound) (a b : Nat) : Option (Option Nat) := reg.arith o r a b

-- rgb-aluvm's float cases, rounding up: 1 + 1, 1 + -1 (+0), largest + 1 overflows; 2 - 1 in
-- 256 bits; inf - -inf, inf - inf (NaN); 2 * 4; 1 / 2, 1 / 0
#guard op .f32 .add .towardPositive 0x3F800000 0x3F800000 == some (some 0x40000000)
#guard op .f32 .add .towardPositive 0x3F800000 0xBF800000 == some (some 0)
#guard op .f32 .add .towardPositive 0x7F7FFFFF 0x3F800000 == some none
#guard op .f256 .sub .towardPositive (0x40000 <<< 236) (0x3FFFF <<< 236) ==
  some (some (0x3FFFF <<< 236))
#guard op .f32 .sub .towardPositive 0x7F800000 0xFF800000 == some (some 0x7F800000)
#guard op .f32 .sub .towardPositive 0x7F800000 0x7F800000 == some none
#guard op .f32 .mul .towardPositive 0x40000000 0x40800000 == some (some 0x41000000)
#guard op .f32 .div .towardPositive 0x3F800000 0x40000000 == some (some 0x3F000000)
#guard op .f32 .div .towardPositive 0x3F800000 0 == some none
-- rgb-aluvm's bf16 cases: 0.5 + 1, 0.5 + -0.5, MAX + 1 (no overflow), 0.5 - 1, 2.5 * 2, 6 / 2,
-- and 6 / 0 kept as infinity
#guard op .f16b .add .towardPositive 0x3F00 0x3F80 == some (some 0x3FC0)
#guard op .f16b .add .towardPositive 0x3F00 0xBF00 == some (some 0)
#guard op .f16b .add .towardPositive 0x7F7F 0x3F80 == some (some 0x7F7F)
#guard op .f16b .sub .towardPositive 0x3F00 0x3F80 == some (some 0xBF00)
#guard op .f16b .mul .towardPositive 0x4020 0x4000 == some (some 0x40A0)
#guard op .f16b .div .towardPositive 0x40C0 0x4000 == some (some 0x4040)
#guard op .f16b .div .towardPositive 0x40C0 0 == some (some 0x7F80)
-- ties to even: 1 + 2^-24 stays 1, rounds up toward +inf; from an odd significand it rounds
-- up to even; bf16 ignores the flag (1 + 2^-8 stays 1 rounding up)
#guard op .f32 .add .nearestEven 0x3F800000 0x33800000 == some (some 0x3F800000)
#guard op .f32 .add .towardPositive 0x3F800000 0x33800000 == some (some 0x3F800001)
#guard op .f32 .add .nearestEven 0x3F800001 0x33800000 == some (some 0x3F800002)
#guard op .f16b .add .towardPositive 0x3F80 0x3B80 == some (some 0x3F80)
#guard op .f64 .add .nearestEven 0x3FB999999999999A 0x3FC999999999999A ==
  some (some 0x3FD3333333333334)
#guard op .f16 .add .nearestEven 0x3C00 0x1400 == some (some 0x3C01)
#guard op .f128 .div .nearestEven 0x3FFF0000000000000000000000000000
  0x40008000000000000000000000000000 == some (some 0x3FFD5555555555555555555555555555)
-- overflow: to nearest and away from zero it empties; toward zero it keeps the largest value
-- (`INEXACT` alone)
#guard op .f32 .mul .nearestEven 0x7F7FFFFF 0x40000000 == some none
#guard op .f32 .mul .towardZero 0x7F7FFFFF 0x40000000 == some (some 0x7F7FFFFF)
#guard op .f32 .mul .towardNegative 0xFF7FFFFF 0x40000000 == some none
#guard op .f32 .mul .towardPositive 0xFF7FFFFF 0x40000000 == some (some 0xFF7FFFFF)
-- underflow: an exact denormal is kept, an inexact one empties
#guard op .f32 .div .nearestEven 0x00800000 0x40000000 == some (some 0x00400000)
#guard op .f32 .div .nearestEven 0x00000001 0x40000000 == some none
-- 1 - 1 rounding down is -0, read as +0; inf * 0 and 0 / 0 are NaN; inf + 1 is inf
#guard op .f32 .sub .towardNegative 0x3F800000 0x3F800000 == some (some 0)
#guard op .f32 .mul .nearestEven 0x7F800000 0 == some none
#guard op .f32 .div .nearestEven 0 0 == some none
#guard op .f32 .add .nearestEven 0x7F800000 0x3F800000 == some (some 0x7F800000)
-- x87 values without their integer bit: 1 + 1 = 0, 1.5 * 1.5 is 0.25, 1.5 - 0.5 is 0.5,
-- 1.5 / 1 takes the zero divisor's all-ones quotient, 1 / 1.5 is 0; 1 / 1.75 and 1 - 0.75
-- panic (a dividend below the divisor, a borrow left)
#guard op .f80 .add .nearestEven 0x3FFF8000000000000000 0x3FFF8000000000000000 == some (some 0)
#guard op .f80 .mul .nearestEven 0x3FFFC000000000000000 0x3FFFC000000000000000 ==
  some (some 0x3FFD8000000000000000)
#guard op .f80 .sub .nearestEven 0x3FFFC000000000000000 0x3FFE8000000000000000 ==
  some (some 0x3FFE8000000000000000)
#guard op .f80 .div .nearestEven 0x3FFFC000000000000000 0x3FFF8000000000000000 ==
  some (some 0x403F8000000000000000)
#guard op .f80 .div .nearestEven 0x3FFF8000000000000000 0x3FFFC000000000000000 == some (some 0)
#guard op .f80 .div .nearestEven 0x3FFF8000000000000000 0x3FFFE000000000000000 == none
#guard op .f80 .sub .nearestEven 0x3FFF8000000000000000 0x3FFEC000000000000000 == none
-- `f512` holds an integer: float arithmetic panics
#guard op .f512 .add .nearestEven 1 2 == none

/-! ## Reads, comparisons, conversions, signs -/

-- reads: -0 is +0, a NaN is empty, x87 1.0 loses its integer bit and its infinity is empty;
-- `f512` reads its integer
#guard RegF.f32.read 0x80000000 == some 0 && RegF.f32.read 0x7FC00001 == none
#guard RegF.f80.read 0x3FFF8000000000000000 == some 0x3FFF0000000000000000
#guard RegF.f80.read 0x7FFF8000000000000000 == none && RegF.f16b.read 0xFF81 == none
#guard RegF.f512.read 0x1FF == some 0x1FF
-- exact order is the float order (bf16 by half's); rounding order flips the exponent's
-- lowest bit and compares bits as integers (-1 above 1, 1 below 0.5); `f256` exact order panics
#guard RegF.f32.order false 0xBF800000 0x3F800000 == some .lt
#guard RegF.f32.order true 0xBF800000 0x3F800000 == some .gt
#guard RegF.f32.order false 0x3F800000 0x3F000000 == some .gt
#guard RegF.f32.order true 0x3F800000 0x3F000000 == some .lt
#guard RegF.f32.order false 0x7F800000 0x7F7FFFFF == some .gt
#guard RegF.f16b.order false 0xBF80 0x3F80 == some .lt
#guard RegF.f256.order false 1 2 == none && RegF.f256.order true 1 2 == some .lt
#guard RegF.f512.order false 2 1 == some .gt
-- between widths: the same width copies (st0 true); otherwise the source's text is read by
-- the target (st0 false): f32 0.1 as "0.100000001", f64 0.1 back to f32 0.1
#guard RegF.f32.cnv .f64 0x3DCCCCCD == some (0x3FB999999DE51C94, false)
#guard RegF.f64.cnv .f32 0x3FB999999999999A == some (0x3DCCCCCD, false)
#guard RegF.f32.cnv .f32 0x3DCCCCCD == some (0x3DCCCCCD, true)
-- bf16 prints through f32 and reads through f32 (ties to even twice); its infinity converts
#guard RegF.f16b.cnv .f64 0x3EAB == some (0x3FD56000055E63B9, false)
#guard RegF.f32.cnv .f16b 0x3DCCCCCD == some (0x3DCD, false)
#guard RegF.f16b.cnv .f32 0x7F80 == some (0x7F800000, false)
#guard RegF.f16.cnv .f16b 0x3C01 == some (0x3F80, false)
-- too large for half is infinity, too small is zero; quad 1.5 into x87; x87 2 + 2^-63
-- (without its integer bit 2^-62) into bf16
#guard RegF.f64.cnv .f16 0x40F1170000000000 == some (0x7C00, false)
#guard RegF.f64.cnv .f16 0x3E112E0BE826D695 == some (0, false)
#guard RegF.f128.cnv .f80 0x3FFF8000000000000000000000000000 ==
  some (0x3FFFC000000000000000, false)
#guard RegF.f80.cnv .f16b 0x40008000000000000001 == some (0x2080, false)
-- panics: an APFloat infinity (its `+Inf` does not parse), an x87 value of significand 0,
-- `f256` or `f512` on either side (`f512` to `f512` too)
#guard RegF.f16.cnv .f32 0x7C00 == none && RegF.f80.cnv .f64 0x3FFF0000000000000000 == none
#guard RegF.f32.cnv .f256 0x3F800000 == none && RegF.f512.cnv .f32 1 == none
#guard RegF.f512.cnv .f512 5 == none
-- into an integer register: `to_i256` toward zero, the low bytes kept, st0 when exact and in
-- range (-1 is 0xFF; 2.5 is 2; 1e300 is the bound 2^255 - 1; -inf is -2^255; -2 widened)
#guard RegF.f32.toInt 0xBF800000 1 == some (0xFF, true)
#guard RegF.f32.toInt 0x40200000 1 == some (2, false)
#guard RegF.f64.toInt 0x7E37E43C8800759C 8 == some (0xFFFFFFFFFFFFFFFF, false)
#guard RegF.f32.toInt 0xFF800000 1 == some (0, false)
#guard RegF.f32.toInt 0xC0000000 128 == some (2 ^ 256 - 2, true)
#guard RegF.f64.toInt 0xBFE0000000000000 32 == some (0, false)
-- bf16 panics; `f512` copies as `cpy`
#guard RegF.f16b.toInt 0x3F80 1 == none
#guard RegF.f512.toInt 0x1FF 1 == some (0xFF, false)
#guard RegF.f512.toInt 0x1FF 8 == some (0x1FF, true)
-- neg flips the sign bit and keeps +0; abs clears it; an `f512` integer cannot be negated
#guard RegF.f32.neg 0x3F800000 == some 0xBF800000 && RegF.f32.neg 0 == some 0
#guard RegF.f32.abs 0xC0000000 == some 0x40000000 && RegF.f16b.neg 0x7F80 == some 0xFF80
#guard RegF.f512.neg 5 == none && RegF.f512.abs 5 == some 5

/-! ## The instructions in the VM -/

def putF (b : RegF) (i v : Nat) : Instr := .putOp (.putF b i (some v))

-- sizes and complexity: clr 2 and put 4 (2); moves, conversions and comparisons 3 (1); the
-- four operations 3 (10); neg and abs 2 (1)
#guard [Instr.putOp (.clrF .f32 0), putF .f32 0 0].map Instr.size == [2, 4]
#guard (Instr.moveOp (.cnvFA .f32 0 .a8 0)).size == 3 &&
  (Instr.cmpOp (.eqF false .f64 0 1)).size == 3
#guard (Instr.arithOp (.addF .nearestEven .f32 0 1)).complexity == 10
#guard (Instr.arithOp (.neg (.f .f32) 0)).size == 2 &&
  (Instr.arithOp (.neg (.f .f32) 0)).complexity == 1
#guard (runE [putF .f32 0 0x3F800000, putF .f32 1 0x3F800000,
  .arithOp (.addF .nearestEven .f32 0 1)]).state.ca0 == 14
-- put keeps the bits: a NaN reads as empty without failing; a missing value fails; clr empties
#guard (regs [putF .f32 0 0x3F800000]).getF .f32 0 == some 0x3F800000
#guard ok [putF .f32 0 0x7FC00000] && (regs [putF .f32 0 0x7FC00000]).getF .f32 0 == none
#guard !ok [.putOp (.putF .f32 0 none)]
#guard (regs [putF .f32 0 0x3F800000, .putOp (.clrF .f32 0)]).getF .f32 0 == none
-- moves copy the read value (-0 arrives as +0, a NaN empties); mov clears its source
#guard let r := regs [putF .f64 0 0x3FF0000000000000, .moveOp (.movF .f64 0 1)]
  r.getF .f64 0 == none && r.getF .f64 1 == some 0x3FF0000000000000
#guard (regs [putF .f32 0 0x80000000, .moveOp (.dupF .f32 0 1)]).fRegs[2 * 32 + 1]! == some 0
#guard (regs [putF .f32 0 0x7FC00000, putF .f32 1 1, .moveOp (.dupF .f32 0 1)]).getF .f32 1 ==
  none
#guard let r := regs [putF .f16 0 0x3C00, putF .f16 1 0x4000, .moveOp (.swpF .f16 0 1)]
  r.getF .f16 0 == some 0x4000 && r.getF .f16 1 == some 0x3C00
-- conversions: between widths `st0` is false even when exact, within one it is true; an
-- integer register converts only when empty; a float into an integer keeps its low bytes
-- (-2.5 is -2, inexact); bf16 into an integer and an infinite half into f32 panic
#guard let c := [putF .f32 0 0x3F800000, .moveOp (.cnvF .f32 0 .f64 1)]
  !ok c && (regs c).getF .f64 1 == some 0x3FF0000000000000
#guard ok [putF .f32 0 0x3F800000, .moveOp (.cnvF .f32 0 .f32 1)]
#guard panics [.put .a8 0 1, .moveOp (.cnvAF .a8 0 .f32 0)] && ok [.moveOp (.cnvAF .a8 0 .f32 0)]
#guard let c := [putF .f32 0 0xC0200000, .moveOp (.cnvFA .f32 0 .a8 1)]
  !ok c && (regs c).a8 1 == some 0xFE
#guard panics [putF .f16b 0 0x3F80, .moveOp (.cnvFA .f16b 0 .a8 1)]
#guard panics [putF .f16 0 0x7C00, .moveOp (.cnvF .f16 0 .f32 1)]
-- comparisons: false with an empty register; the rounding order flips the exponent's low
-- bit (1 is not above 0.5); eq compares read bits (-0 equals +0); an exact f256 order panics
#guard ok [putF .f32 0 0x40000000, putF .f32 1 0x3F800000, .cmpOp (.gtF false .f32 0 1)]
#guard !ok [putF .f32 0 0x3F800000, putF .f32 1 0x3F000000, .cmpOp (.gtF true .f32 0 1)]
#guard !ok [putF .f32 0 0x3F800000, .cmpOp (.ltF false .f32 0 1)]
#guard ok [putF .f32 0 0x80000000, putF .f32 1 0, .cmpOp (.eqF false .f32 0 1)]
#guard !ok [.cmpOp (.eqF false .f32 0 1)]
#guard panics [putF .f256 0 1, putF .f256 1 2, .cmpOp (.gtF false .f256 0 1)]
-- arithmetic: 7 / 2 = 3.5; an overflow empties to nearest and keeps the largest value toward
-- zero; f512 panics; neg flips the sign, and empties an f512 integer, which abs keeps
#guard (regs [putF .f32 0 0x40E00000, putF .f32 1 0x40000000,
  .arithOp (.divF .nearestEven .f32 0 1)]).getF .f32 1 == some 0x40600000
#guard !ok [putF .f32 0 0x7F7FFFFF, putF .f32 1 0x40000000, .arithOp (.mulF .nearestEven .f32 0 1)]
#guard ok [putF .f32 0 0x7F7FFFFF, putF .f32 1 0x40000000, .arithOp (.mulF .towardZero .f32 0 1)]
#guard panics [putF .f512 0 1, putF .f512 1 2, .arithOp (.addF .nearestEven .f512 0 1)]
#guard (regs [putF .f64 0 0x3FF0000000000000, .arithOp (.neg (.f .f64) 0)]).getF .f64 0 ==
  some 0xBFF0000000000000
#guard !ok [putF .f512 0 5, .arithOp (.neg (.f .f512) 0)] &&
  ok [putF .f512 0 5, .arithOp (.abs (.f .f512) 0)]

/-! ## A custom schema: outputs bounded in float arithmetic -/

/-- Transfer: conservation (error 60), then at most `7 / 2` outputs, the bound divided in
`f32` and converted toward zero into `a16` (error 61). -/
def fcaLib : Lib where
  id := "alu:fca"
  code :=
    [ .put .a8 0 60, .svs osAsset, .test, .put .a8 0 61
    , putF .f32 0 0x40E00000, putF .f32 1 0x40000000, .arithOp (.divF .nearestEven .f32 0 1)
    , .test, .moveOp (.cnvFA .f32 1 .a16 2), .cns osAsset 1
    , .cmpOp (.gtA false .a16 1 2), .inv, .test, .ret ]

def fca : Schema where
  name := "FloatCappedAsset"
  globalTypes := OrdMap.ofList
    [ (gsNominal, global .assetSpec "spec"), (gsTerms, global .contractTerms "terms")
    , (gsIssuedSupply, global .amount "issuedSupply") ]
  ownedTypes := OrdMap.ofList [(osAsset, asset)]
  genesis :=
    { globals := OrdMap.ofList [(gsNominal, .once), (gsTerms, .once), (gsIssuedSupply, .once)]
      assignments := OrdMap.ofList [(osAsset, .onceOrMore)]
      validator := some niaGenesisSite }
  transitions := OrdMap.ofList
    [(tsTransfer, ⟨transferOf osAsset .onceOrMore (some ⟨fcaLib.id, 0⟩), "transfer"⟩)]
  defaultAssignment := some osAsset

def fcaRules : SchemaRules := ⟨fca, [niaLib, fcaLib]⟩

def fg : Genesis :=
  { schemaId := fca.schemaId, timestamp := 1713261744, chainNet := .bitcoinRegtest
    globals := OrdMap.ofList
      [ (gsNominal, [⟨.assetSpec spec⟩]), (gsTerms, [⟨.contractTerms terms⟩])
      , (gsIssuedSupply, [amt 12]) ]
    assignments := OrdMap.ofList [(osAsset, .fungible [(gseal 1, ⟨12⟩)])] }

/-- Spend the genesis output into outputs of `outs`. -/
def fcaMove (outs : List UInt64) : Transition :=
  { contractId := fg.contractId, transitionType := tsTransfer
    inputs := OrdSet.ofList [⟨fg.id, osAsset, 0⟩]
    assignments := OrdMap.ofList
      [(osAsset, .fungible (outs.zipIdx.map fun (a, i) => (wseal (i + 1), ⟨a⟩)))] }

def fcaCheck (t : Transition) : Except ValidationError Status :=
  check fcaRules fg [witness fg.contractId [coin 1] [t]]

-- the rules hold the routine's library; the genesis and a transfer into three outputs validate
#guard SchemaRules.make fca [niaLib, fcaLib] matches .ok _
#guard check fcaRules fg [] matches .ok _
#guard fcaCheck (fcaMove [4, 4, 4]) matches .ok _
-- four outputs pass the float bound of 3 (error 61); a sum other than the input fails first
-- (error 60)
#guard failsWith (fcaCheck (fcaMove [3, 3, 3, 3])) (fcaMove [3, 3, 3, 3]).id 61
#guard failsWith (fcaCheck (fcaMove [4, 4, 3])) (fcaMove [4, 4, 3]).id 60

end Rgb.Examples.AluFloatScenarios
