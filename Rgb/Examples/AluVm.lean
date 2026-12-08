import Rgb.Examples.Schemas

/-!
# AluVM scenarios

Each instruction group of the VM as rgb-aluvm runs it (its own tests where it has them), the
limits of a run, and a custom schema whose routine validates through routines, a call into
another library, byte registers and a digest.
-/

namespace Rgb.Examples.AluVmScenarios

open Rgb Rgb.Schemas Rgb.Examples.SchemaScenarios

/-! ## Support -/

def lib (code : List Instr) : Lib := ⟨"alu:test", code⟩
/-- Run `code` from offset 0 with the libraries `others` beside it. -/
def runE (code : List Instr) (init : VmState := {}) (others : List Lib := []) : VmEnd :=
  runVmEnd (lib code :: others) ⟨"alu:test", 0⟩ ctx init
def ok (code : List Instr) (init : VmState := {}) (others : List Lib := []) : Bool :=
  (runE code init others).result.ok
def regs (code : List Instr) (init : VmState := {}) : CoreRegs := (runE code init).state.toCoreRegs
def panics (code : List Instr) : Bool := (runE code).panicked
/-- `put s16[k]` with the bytes of `s`. -/
def puts (k : Nat) (s : String) : Instr := .bytesOp (.put k (Bytes.ofString s) false)
def putR (b : RegR) (i v : Nat) : Instr := .putOp (.putR b i (some v))
/-- `add`, `sub`, `mul`, `div` with flags: `sg` signed, `wr` wrapping. -/
def add (sg wr : Bool) (b : RegA) (s d : Nat) : Instr := .arithOp (.addA ⟨sg, wr⟩ b s d)
def sub (sg wr : Bool) (b : RegA) (s d : Nat) : Instr := .arithOp (.subA ⟨sg, wr⟩ b s d)
def mul (sg wr : Bool) (b : RegA) (s d : Nat) : Instr := .arithOp (.mulA ⟨sg, wr⟩ b s d)
def div (sg wr : Bool) (b : RegA) (s d : Nat) : Instr := .arithOp (.divA ⟨sg, wr⟩ b s d)
/-- The registers after `code`, then `i` run as an instruction value (`exec`), which keeps both
integer flags where a library's bytecode keeps one (`IntFlags.decoded`). -/
def execAfter (code : List Instr) (i : Instr) : CoreRegs :=
  (exec ctx ⟨"alu:test", 0⟩ (runE code).state i).state.toCoreRegs

/-! ## Put -/

-- `put` sets a register; a value the data segment cannot hold clears it and fails
#guard (regs [.put .a16 0 5]).a16 0 == some 5 && ok [.put .a16 0 5]
#guard !ok [.put .a8 0 1, .putOp (.putA .a8 0 none)] &&
  (regs [.put .a8 0 1, .putOp (.putA .a8 0 none)]).a8 0 == none
#guard !ok [.putOp (.putA .a8 0 (some 256))]
-- `putif` fills an empty register; a set one keeps its value and fails
#guard (regs [.putOp (.putIfA .a8 1 (some 2))]).a8 1 == some 2
#guard !ok [.put .a8 0 1, .putOp (.putIfA .a8 0 (some 2))] &&
  (regs [.put .a8 0 1, .putOp (.putIfA .a8 0 (some 2))]).a8 0 == some 1
#guard ok [.put .a8 0 1, .putOp (.putIfA .a8 0 none)]
-- `clr` empties a register and leaves `st0`
#guard ok [.put .a8 0 1, .putOp (.clrA .a8 0)] &&
  (regs [.put .a8 0 1, .putOp (.clrA .a8 0)]).a8 0 == none
#guard (regs [putR .r256 3 (2 ^ 200)]).getR .r256 3 == some (2 ^ 200)
#guard !ok [.putOp (.putR .r160 0 none)] && ok [.putOp (.putIfR .r160 0 (some 1))]

/-! ## Move -/

-- `mov` clears its source, also when it is the destination; `dup` keeps it; `swp` swaps
#guard (regs [.put .a8 0 7, .moveOp (.movA .a8 0 1)]).a8 1 == some 7 &&
  (regs [.put .a8 0 7, .moveOp (.movA .a8 0 1)]).a8 0 == none
#guard (regs [.put .a8 0 7, .moveOp (.movA .a8 0 0)]).a8 0 == none
#guard (regs [.put .a8 0 7, .moveOp (.dupA .a8 0 1)]).a8 0 == some 7
#guard let r := regs [putR .r160 0 7, .moveOp (.dupR .r160 0 1), .moveOp (.movR .r160 0 2)]
  r.getR .r160 0 == none && r.getR .r160 1 == some 7 && r.getR .r160 2 == some 7
#guard let r := regs [.put .a8 0 1, .put .a8 1 2, .moveOp (.swpA .a8 0 1)]
  r.a8 0 == some 2 && r.a8 1 == some 1
-- `cpy` into a narrower register keeps the low bytes and fails; from an empty one it passes
#guard !ok [.put .a16 0 300, .moveOp (.cpyA .a16 0 .a8 1)] &&
  (regs [.put .a16 0 300, .moveOp (.cpyA .a16 0 .a8 1)]).a8 1 == some 44
#guard ok [.put .a8 0 200, .moveOp (.cpyA .a8 0 .a64 1)] &&
  (regs [.put .a8 0 200, .moveOp (.cpyA .a8 0 .a64 1)]).a64 1 == some 200
#guard ok [.moveOp (.cpyA .a8 5 .a16 1)] && (regs [.moveOp (.cpyA .a8 5 .a16 1)]).a16 1 == none
-- `cnv` stores through a signed layout: 0xFFFF keeps one byte
#guard ok [.put .a16 0 65535, .moveOp (.cnvA .a16 0 .a16 1)] &&
  (regs [.put .a16 0 65535, .moveOp (.cnvA .a16 0 .a16 1)]).a16 1 == some 255
#guard (regs [.put .a8 0 255, .moveOp (.cnvA .a8 0 .a8 1)]).a8 1 == some 255
-- `cpy` between byte registers; `spy` swaps an integer and a byte register
#guard !ok [putR .r256 0 (2 ^ 200), .moveOp (.cpyR .r256 0 .r128 1)] &&
  (regs [putR .r256 0 (2 ^ 200), .moveOp (.cpyR .r256 0 .r128 1)]).getR .r128 1 == some 0
#guard let c := [.put .a64 0 9, putR .r128 0 7, .moveOp (.spyAR .a64 0 .r128 0)]
  ok c && (regs c).a64 0 == some 7 && (regs c).getR .r128 0 == some 9
#guard let c := [.put .a8 0 1, putR .r128 0 300, .moveOp (.spyAR .a8 0 .r128 0)]
  !ok c && (regs c).a8 0 == some 44 && (regs c).getR .r128 0 == some 1

/-! ## Compare -/

-- unsigned and signed order: 5 > 255 only as signed (255 is -1)
#guard ok [.put .a8 0 5, .put .a8 1 3, .cmpOp (.gtA false .a8 0 1)]
#guard !ok [.put .a8 0 5, .put .a8 1 255, .cmpOp (.gtA false .a8 0 1)] &&
  ok [.put .a8 0 5, .put .a8 1 255, .cmpOp (.gtA true .a8 0 1)]
-- signed: zero is not positive, so it compares as bytes below every negative value, and a
-- negative value keeps the bytes `to_u1024_bytes` leaves it (-1 below -256 in `a16`)
#guard ok [.put .a8 0 0, .put .a8 1 255, .cmpOp (.ltA true .a8 0 1)]
#guard ok [.put .a16 0 65535, .put .a16 1 65280, .cmpOp (.ltA true .a16 0 1)]
-- an empty operand fails
#guard !ok [.put .a8 0 5, .cmpOp (.gtA false .a8 0 1)]
-- `eq.n` fails without both values; `eq.e` passes when either is empty
#guard !ok [.cmpOp (.eqA false .a8 0 1)] && ok [.cmpOp (.eqA true .a8 0 1)]
#guard ok [.put .a8 0 3, .cmpOp (.eqA true .a8 0 1)]
#guard ok [.put .a8 0 3, .put .a8 1 3, .eqn .a8 0 1] &&
  !ok [.put .a8 0 3, .put .a8 1 4, .eqn .a8 0 1]
-- byte registers compare as numbers; above 1024 bits the comparison panics
#guard ok [putR .r256 0 (2 ^ 200), putR .r256 1 5, .cmpOp (.gtR .r256 0 1)] &&
  !ok [putR .r256 0 (2 ^ 200), putR .r256 1 5, .cmpOp (.ltR .r256 0 1)]
#guard ok [.cmpOp (.ifnR .r512 0)] && !ok [putR .r512 0 0, .cmpOp (.ifnR .r512 0)]
#guard panics [putR .r2048 0 (2 ^ 1500), putR .r2048 1 1, .cmpOp (.gtR .r2048 0 1)]
-- `ifz` needs a set zero; `ifn` an empty register
#guard !ok [.ifz .a8 0] && ok [.put .a8 0 0, .ifz .a8 0] && ok [.cmpOp (.ifnA .a8 0)]
#guard ok [.put .a16 0 0, .cmpOp (.ifzR .r128 0), .inv]
-- `st` merges `st0`: `st.+` keeps a full `a8` and panics above it; `and`/`or`; an empty
-- register takes `st0`
#guard (regs [.put .a8 0 255, .cmpOp (.st .add .a8 0)]).a8 0 == some 255
#guard (regs [.put .a8 0 4, .cmpOp (.st .add .a8 0)]).a8 0 == some 5
#guard panics [.put .a16 0 4, .cmpOp (.st .add .a16 0)]
#guard (regs [.put .a16 0 4, .cmpOp (.st .or .a16 0)]).a16 0 == some 5
#guard (regs [.put .a16 0 6, .cmpOp (.st .and .a16 0)]).a16 0 == some 0
#guard (regs [.cmpOp (.st .add .a16 3)]).a16 3 == some 1
#guard (regs [.inv, .cmpOp (.st .set .a8 0)]).a8 0 == some 0

/-! ## Arithmetic -/

-- checked addition clears the result and fails on overflow; wrapping keeps the low byte
#guard !ok [.put .a8 0 200, .put .a8 1 100, .addUc .a8 0 1] &&
  (regs [.put .a8 0 200, .put .a8 1 100, .addUc .a8 0 1]).a8 1 == none
#guard (execAfter [.put .a8 0 200, .put .a8 1 100] (add false true .a8 0 1)).a8 1 == some 44
-- a library's bytecode keeps one flag bit, which decoding reads as both: its unsigned wrapping
-- addition is checked and its signed checked one wraps
#guard (regs [.put .a8 0 200, .put .a8 1 100, add false true .a8 0 1]).a8 1 == none
#guard (regs [.put .a8 0 100, .put .a8 1 100, add true false .a8 0 1]).a8 1 == some 200
-- an unsigned difference below zero is none, even wrapping
#guard !ok [.put .a8 0 3, .put .a8 1 5, .subUc .a8 0 1] &&
  !ok [.put .a8 0 3, .put .a8 1 5, sub false true .a8 0 1]
#guard (regs [.put .a8 0 5, .put .a8 1 3, .subUc .a8 0 1]).a8 1 == some 2
-- signed: -1 stores as 0xFF in `a8` but as 255 in `a16` (the store keeps one byte of it)
#guard (regs [.put .a8 0 0, .put .a8 1 1, sub true false .a8 0 1]).a8 1 == some 255
#guard (regs [.put .a16 0 0, .put .a16 1 1, sub true false .a16 0 1]).a16 1 == some 255
#guard (regs [.put .a16 0 0, .put .a16 1 2, sub true false .a16 0 1]).a16 1 == some 254
-- signed overflow is none unless wrapping
#guard !(execAfter [.put .a8 0 100, .put .a8 1 100] (add true false .a8 0 1)).st0
#guard ok [.put .a8 0 100, .put .a8 1 100, add true false .a8 0 1]
#guard (regs [.put .a8 0 100, .put .a8 1 100, add true true .a8 0 1]).a8 1 == some 200
#guard !ok [.put .a16 0 300, .put .a16 1 300, mul false false .a16 0 1] &&
  (execAfter [.put .a16 0 300, .put .a16 1 300] (mul false true .a16 0 1)).a16 1 == some 24464
#guard (regs [.put .a16 0 300, .put .a16 1 300, mul false true .a16 0 1]).a16 1 == none
-- division: by zero fails; zero divided is zero; the unsigned quotient takes a signed layout,
-- so 0xFFFF / 1 keeps one byte
#guard !ok [.put .a8 0 7, .put .a8 1 0, div false false .a8 0 1]
#guard (regs [.put .a8 0 0, .put .a8 1 5, div false false .a8 0 1]).a8 1 == some 0
#guard (regs [.put .a8 0 7, .put .a8 1 2, div false false .a8 0 1]).a8 1 == some 3
#guard (regs [.put .a16 0 65535, .put .a16 1 1, div false false .a16 0 1]).a16 1 == some 255
-- signed: -7 / 2 is -3 toward zero, -4 Euclidean (a library's checked division too); -128 / -1
-- does not fit
#guard (execAfter [.put .a8 0 249, .put .a8 1 2] (div true false .a8 0 1)).a8 1 == some 253
#guard (regs [.put .a8 0 249, .put .a8 1 2, div true false .a8 0 1]).a8 1 == some 252
#guard (regs [.put .a8 0 249, .put .a8 1 2, div true true .a8 0 1]).a8 1 == some 252
#guard !ok [.put .a8 0 128, .put .a8 1 255, div true false .a8 0 1]
-- amplify's signed division panics when the signs differ and the dividend needs fewer bits:
-- -1 / 2 and -1 / 127 (Euclidean); -2 / 3 needs as many bits, 0 toward zero and -1 Euclidean
#guard panics [.put .a8 0 255, .put .a8 1 2, div true false .a8 0 1]
#guard panics [.put .a8 0 255, .put .a8 1 127, div true true .a8 0 1]
#guard (execAfter [.put .a8 0 254, .put .a8 1 3] (div true false .a8 0 1)).a8 1 == some 0
#guard (regs [.put .a8 0 254, .put .a8 1 3, div true false .a8 0 1]).a8 1 == some 255
#guard (regs [.put .a8 0 254, .put .a8 1 3, div true true .a8 0 1]).a8 1 == some 255
-- `i1024::MIN` in `a1024`: MIN + -1 and 2^1022 - MIN wrap unnoticed, MIN * 1 overflows,
-- MIN * -1 is MIN, MIN / -2 is 0 (1 in a library, where the division is Euclidean)
#guard (regs [.put .a1024 0 (2 ^ 1023), .put .a1024 1 (2 ^ 1024 - 1),
  add true false .a1024 0 1]).getA .a1024 1 == some (2 ^ 1023 - 1)
#guard (regs [.put .a1024 0 (2 ^ 1022), .put .a1024 1 (2 ^ 1023),
  sub true false .a1024 0 1]).getA .a1024 1 == some (2 ^ 1023 + 2 ^ 1022)
#guard !ok [.put .a1024 0 (2 ^ 1023), .put .a1024 1 1, mul true false .a1024 0 1]
#guard (regs [.put .a1024 0 (2 ^ 1023), .put .a1024 1 (2 ^ 1024 - 1),
  mul true false .a1024 0 1]).getA .a1024 1 == some (2 ^ 1023)
#guard (execAfter [.put .a1024 0 (2 ^ 1023), .put .a1024 1 (2 ^ 1024 - 2)]
  (div true false .a1024 0 1)).getA .a1024 1 == some 0
#guard (regs [.put .a1024 0 (2 ^ 1023), .put .a1024 1 (2 ^ 1024 - 2),
  div true false .a1024 0 1]).getA .a1024 1 == some 1
-- `rem` reads both values as signed: 200 % 10 is -56 % 10 = -6, stored as 250
#guard (regs [.put .a8 0 17, .put .a8 1 5, .arithOp (.rem .a8 0 .a8 1)]).a8 1 == some 2
#guard (regs [.put .a8 0 200, .put .a8 1 10, .arithOp (.rem .a8 0 .a8 1)]).a8 1 == some 250
#guard !ok [.put .a8 0 200, .put .a8 1 0, .arithOp (.rem .a8 0 .a8 1)]
-- `rem` panics above 128 bits and for `i128::MIN % -1`
#guard panics [.put .a256 0 7, .put .a8 1 5, .arithOp (.rem .a256 0 .a8 1)]
#guard panics [.put .a8 0 7, .put .a256 1 5, .arithOp (.rem .a8 0 .a256 1)]
#guard panics [.put .a128 0 (2 ^ 127), .put .a8 1 255, .arithOp (.rem .a128 0 .a8 1)]
-- `stp` adds a step, checked; -128 subtracts 128
#guard !ok [.put .a8 0 250, .arithOp (.stp .a8 0 10)]
#guard (regs [.put .a8 0 200, .arithOp (.stp .a8 0 (-128))]).a8 0 == some 72
#guard !ok [.put .a8 0 100, .arithOp (.stp .a8 0 (-128))]
-- an unsigned value has no negation; its absolute value is itself
#guard !ok [.put .a8 0 5, .arithOp (.neg (.a .a8) 0)] &&
  (regs [.put .a8 0 5, .arithOp (.neg (.a .a8) 0)]).a8 0 == none
#guard ok [.put .a8 0 5, .arithOp (.abs (.a .a8) 0)] &&
  (regs [.put .a8 0 5, .arithOp (.abs (.a .a8) 0)]).a8 0 == some 5

/-! ## Bitwise -/

/-- `op a8[0]` by the amount in `a8[1]`. -/
def shifted (v s : Nat) (op : Instr) : Option Nat := (regs [.put .a8 0 v, .put .a8 1 s, op]).a8 0

-- AluVM's `bitwise.rs` tests: 6 << 2, 9 >> 1, 131 rotated left by 1, 129 right by 1, 192 reversed
#guard shifted 6 2 (.bitOp (.shl .a8 1 (.a .a8) 0)) == some 24
#guard shifted 9 1 (.bitOp (.shrA false .a8 1 .a8 0)) == some 4
#guard shifted 131 1 (.bitOp (.scl .a8 1 (.a .a8) 0)) == some 7
#guard shifted 129 1 (.bitOp (.scr .a8 1 (.a .a8) 0)) == some 192
#guard shifted 1 2 (.bitOp (.scr .a8 1 (.a .a8) 0)) == some 64
#guard (regs [.put .a8 0 192, .bitOp (.revA .a8 0)]).a8 0 == some 3
#guard (regs [.put .a8 0 1, .bitOp (.revA .a8 0)]).a8 0 == some 128
-- the same on `a16`: -1 << 1, -7 rotated left by 2; -2 >> 1 signed is -1, stored as 255
#guard (regs [.put .a16 0 65535, .put .a8 1 1, .bitOp (.shl .a8 1 (.a .a16) 0)]).a16 0 ==
  some 65534
#guard (regs [.put .a16 0 65529, .put .a8 1 2, .bitOp (.scl .a8 1 (.a .a16) 0)]).a16 0 ==
  some 65511
#guard (regs [.put .a16 0 65534, .put .a8 1 1, .bitOp (.shrA true .a8 1 .a16 0)]).a16 0 ==
  some 255
-- a signed shift right is amplify's: logical in 1024 bits, then the top bit set again, so -4 >> 2
-- in `a1024` keeps zeros below the top bit, and -128 >> 1020 in `a8` is 15
#guard (regs [.put .a1024 0 (2 ^ 1024 - 4), .put .a8 1 2, .bitOp (.shrA true .a8 1 .a1024 0)]).getA
  .a1024 0 == some (2 ^ 1023 + 2 ^ 1022 - 1)
#guard (regs [.put .a8 0 128, .put .a16 1 1020, .bitOp (.shrA true .a16 1 .a8 0)]).a8 0 == some 15
-- `st0` takes the bit shifted out first: the top bit left, the low bit right
#guard !ok [.put .a8 0 6, .put .a8 1 2, .bitOp (.shl .a8 1 (.a .a8) 0)] &&
  ok [.put .a8 0 129, .put .a8 1 1, .bitOp (.shl .a8 1 (.a .a8) 0)]
#guard ok [.put .a8 0 9, .put .a8 1 1, .bitOp (.shrA false .a8 1 .a8 0)]
-- shifting an empty `a8` fails; above `a8` it panics (a 1-byte default is indexed)
#guard !ok [.put .a8 1 1, .bitOp (.shl .a8 1 (.a .a8) 0)] &&
  panics [.put .a8 1 1, .bitOp (.shl .a8 1 (.a .a16) 0)]
#guard panics [.put .a8 1 1, .bitOp (.scl .a8 1 (.a .a32) 0)]
-- and, or, xor, not; an empty operand clears the destination
#guard let r := regs [.put .a8 0 12, .put .a8 1 10, .bitOp (.and (.a .a8) 0 1 2),
    .bitOp (.or (.a .a8) 0 1 3), .bitOp (.xor (.a .a8) 0 1 4)]
  r.a8 2 == some 8 && r.a8 3 == some 14 && r.a8 4 == some 6
#guard (regs [.put .a8 0 12, .put .a8 2 1, .bitOp (.and (.a .a8) 0 1 2)]).a8 2 == none
#guard (regs [.put .a16 0 1, .bitOp (.not (.a .a16) 0)]).a16 0 == some 65534
#guard panics [putR .r2048 0 (2 ^ 1500), putR .r2048 1 1, .bitOp (.and (.r .r2048) 0 1 2)]
-- byte registers shift in place by `a8`/`a16` (empty: 0) and reverse every bit
#guard (regs [putR .r128 0 1, .put .a16 0 127, .bitOp (.shl .a16 0 (.r .r128) 0)]).getR .r128 0
  == some (2 ^ 127)
#guard ok [putR .r128 0 (2 ^ 127), .bitOp (.shl .a8 0 (.r .r128) 0)]
#guard (regs [putR .r128 0 (2 ^ 127 + 1), .put .a8 0 1, .bitOp (.scl .a8 0 (.r .r128) 0)]).getR
  .r128 0 == some 3
#guard (regs [putR .r128 0 1, .bitOp (.revR .r128 0)]).getR .r128 0 == some (2 ^ 127)
#guard let c := [putR .r128 0 3, .put .a8 0 1, .bitOp (.shrR .a8 0 .r128 0)]
  ok c && (regs c).getR .r128 0 == some 1
#guard (regs [putR .r128 0 1, .put .a8 0 1, .bitOp (.scr .a8 0 (.r .r128) 0)]).getR .r128 0 ==
  some (2 ^ 127)
-- a byte register rotated right sets `st0` to its low bit before
#guard ok [putR .r128 0 1, .bitOp (.scr .a8 0 (.r .r128) 0)] &&
  !ok [putR .r128 0 (2 ^ 127), .bitOp (.scr .a8 0 (.r .r128) 0)]
-- an empty byte register stays empty and leaves `st0`
#guard ok [.bitOp (.shrR .a8 0 .r128 0)] &&
  (regs [.bitOp (.shrR .a8 0 .r128 0)]).getR .r128 0 == none

/-! ## Byte strings -/

def fruit : List Instr :=
  [puts 1 "apple_banana_kiwi", puts 2 "apple@banana@kiwi"]
/-- The `n`-th conjoint fragment of `fruit`: offset `a16[1]`, length `a16[2]`. -/
def con (n : Nat) : Option Nat × Option Nat :=
  let r := regs (fruit ++ [.put .a16 0 n, .bytesOp (.con 1 2 0 1 2)])
  (r.a16 1, r.a16 2)

-- AluVM's `bytes_con_test`: apple, banana and kiwi are the fragments 0, 1 and 2
#guard con 0 == (some 0, some 5) && con 1 == (some 6, some 6) && con 2 == (some 13, some 4)
#guard con 3 == (none, none) && !ok (fruit ++ [.put .a16 0 3, .bytesOp (.con 1 2 0 1 2)])
-- `find` counts overlapping occurrences; an empty pattern panics
#guard (regs [puts 0 "abababa", puts 1 "aba", .bytesOp (.find 0 1)]).a16 0 == some 3
#guard panics [puts 0 "abc", puts 1 "", .bytesOp (.find 0 1)]
#guard !ok [puts 0 "abc", .bytesOp (.find 0 1)]
-- `fill` creates the string, zero-padding it when it extends it; without `extend` a string not
-- longer than the end fails (an empty string is left); a start past the end panics
#guard (regs [.put .a16 0 2, .put .a16 1 4, .put .a8 0 7, .bytesOp (.fill 0 0 1 0 true)]).s16 0
  == some [0, 0, 7, 7]
#guard let c := [.put .a16 0 2, .put .a16 1 4, .put .a8 0 7, .bytesOp (.fill 0 0 1 0 false)]
  !ok c && (regs c).s16 0 == some []
#guard !ok [puts 0 "abcd", .put .a16 0 0, .put .a16 1 4, .put .a8 0 7,
  .bytesOp (.fill 0 0 1 0 false)]
#guard (regs [puts 0 "abcde", .put .a16 0 0, .put .a16 1 4, .put .a8 0 120,
  .bytesOp (.fill 0 0 1 0 false)]).s16 0 == some (Bytes.ofString "xxxxe")
#guard panics [.put .a16 0 4, .put .a16 1 2, .put .a8 0 7, .bytesOp (.fill 0 0 1 0 true)]
-- `len` must fit its register; `cnt` counts a byte; `eq` holds for two empty registers
#guard (regs [puts 0 "banana", .bytesOp (.len 0 .a8 3)]).a8 3 == some 6
#guard let c := [.bytesOp (.put 0 (List.replicate 300 0) false), .bytesOp (.len 0 .a8 3)]
  !ok c && (regs c).a8 3 == none
-- the bound is the register's: 255 bytes fit `a8`, 256 do not
#guard (regs [.bytesOp (.put 0 (List.replicate 255 0) false), .bytesOp (.len 0 .a8 3)]).a8 3 ==
  some 255 && !ok [.bytesOp (.put 0 (List.replicate 256 0) false), .bytesOp (.len 0 .a8 3)]
#guard (regs [puts 0 "banana", .put .a8 0 97, .bytesOp (.cnt 0 0 1)]).a16 1 == some 3
#guard ok [.bytesOp (.eq 0 1)] && ok [puts 0 "a", puts 1 "a", .bytesOp (.eq 0 1)] &&
  !ok [puts 0 "a", .bytesOp (.eq 0 1)]
-- `put` from a short data segment fails; `mov`, `swp` and `rev`
#guard !ok [.bytesOp (.put 0 [1] true)]
#guard let r := regs [puts 0 "ab", .bytesOp (.mov 0 1)]
  r.s16 0 == none && r.s16 1 == some (Bytes.ofString "ab")
#guard (regs [puts 0 "ab", .bytesOp (.mov 0 0)]).s16 0 == some (Bytes.ofString "ab")
#guard (regs [puts 0 "abc", .bytesOp (.rev 0 1)]).s16 1 == some (Bytes.ofString "cba")
#guard (regs [puts 0 "a", .bytesOp (.swp 0 1)]).s16 1 == some (Bytes.ofString "a")
-- `extr` into a byte register reads a little-endian number; a read past the end keeps the bytes
-- it has and fails; an offset at the end clears the register and fails
#guard (regs [.bytesOp (.put 0 [1, 2] false), .put .a16 0 0, .bytesOp (.extr 0 (.r .r128) 0 0)]
  ).getR .r128 0 == some 513
#guard let c := [.bytesOp (.put 0 [1, 2, 3] false), .put .a16 0 1,
  .bytesOp (.extr 0 (.a .a32) 0 0)]
  !ok c && (regs c).a32 0 == some 0x0302
#guard let c := [.bytesOp (.put 0 [1, 2, 3] false), .put .a16 0 3, .put .a32 0 9,
  .bytesOp (.extr 0 (.a .a32) 0 0)]
  !ok c && (regs c).a32 0 == none
-- `join` copies a first string onto an empty second; a nonempty second panics
#guard (regs [puts 0 "ab", puts 1 "", .bytesOp (.join 0 1 2)]).s16 2 == some (Bytes.ofString "ab")
#guard panics [puts 0 "ab", puts 1 "c", .bytesOp (.join 0 1 2)]
#guard !ok [puts 0 "ab", .bytesOp (.join 0 1 2)]
-- `inj` panics once its operands are set, and so do `splt`, `ins` and `del`
#guard panics [puts 0 "ab", .put .a8 0 1, .put .a16 0 0, .bytesOp (.inj 0 (.a .a8) 0 0)]
#guard !ok [.put .a8 0 1, .put .a16 0 0, .bytesOp (.inj 0 (.a .a8) 0 0)] &&
  (regs [.put .a8 0 1, .put .a16 0 0, .bytesOp (.inj 0 (.a .a8) 0 0)]).a8 0 == none
#guard panics [.bytesOp (.splt 0 0 1 2)] && panics [.bytesOp (.ins 0 0 1)] &&
  panics [.bytesOp (.del 0 1)]

/-! ## Digests -/

-- one string, one digest; another string, another; an empty register fails
#guard ok [puts 0 "x", puts 1 "x", .digestOp (.sha256 0 0), .digestOp (.sha256 1 1),
  .cmpOp (.eqR false .r256 0 1)]
#guard !ok [puts 0 "x", puts 1 "y", .digestOp (.sha256 0 0), .digestOp (.sha256 1 1),
  .cmpOp (.eqR false .r256 0 1)]
#guard !ok [.digestOp (.sha512 0 0)] && (regs [.digestOp (.sha512 0 0)]).getR .r512 0 == none
#guard (regs [puts 0 "x", .digestOp (.ripemd 0 2)]).getR .r160 2 ==
  some (Bytes.leValue (aluDigest "ripemd160" (Bytes.ofString "x") 20).reverse)

/-! ## Control flow and limits -/

def helper (code : List Instr) : Lib := ⟨"alu:helper", code⟩
def helperSite : LibSite := ⟨"alu:helper", 0⟩

-- AluVM's `core_regs.rs` tests: calls push return sites that `ret` pops in turn; a full stack
-- takes no call
#guard let site (n : Nat) : LibSite := ⟨"alu:test", n⟩
  match (({} : CoreRegs).call (site 3)).bind (·.call (site 7)) with
  | some r => r.cp0 == 2 && (r.ret?.map (·.1)) == some (site 7) &&
    ((r.ret?.bind (·.2.ret?)).map (·.1)) == some (site 3) &&
    ((r.ret?.bind (·.2.ret?)).bind (·.2.ret?)).isNone
  | none => false
#guard (({ cp0 := 65535 } : CoreRegs).call ⟨"alu:test", 3⟩).isNone
-- AluVM's `vm.rs` tests: a routine and a call return after themselves, also by running off the
-- end of their code; a call into an absent library fails
#guard !ok [.routine 4, .fail, .ret] && ok [.routine 4, .ret, .ret]
#guard !ok [.call helperSite, .fail, .ret] {} [helper [.ret]] &&
  ok [.call helperSite, .ret, .ret] {} [helper [.ret]]
#guard !ok [.routine 4, .fail, .test] && ok [.routine 4, .ret, .test]
#guard !ok [.call helperSite, .fail, .ret] {} [helper [.test]] &&
  ok [.call helperSite, .ret, .ret] {} [helper [.test]]
#guard !ok [.call helperSite, .ret] && !ok [.exec helperSite]
-- `exec` continues without a return site; a return to the end of the code fails
#guard ok [.exec helperSite, .fail] {} [helper [.ret]]
#guard !ok [.jmp 4, .ret, .routine 3]
-- calls count as jumps: a routine calling itself fails at the 65 536th call
#guard !ok [.routine 0] && (runE [.routine 0]).state.cy0 == 65535
-- complexity adds up after each instruction and stops a run at the limit (put: 2 each)
#guard (runE [.put .a8 0 0, .put .a8 0 0]).state.ca0 == 4
#guard !ok [.put .a8 0 0, .put .a8 0 0] { cl0 := some 4 } &&
  ok [.put .a8 0 0, .put .a8 0 0] { cl0 := some 5 }
-- a code that names no instruction fails (here BLAKE3's, which the decoder reads as RGB's)
#guard !ok [.reserved 0x84]
-- the decoder does not read a `nop`: a run that reaches it never ends, its `ca0` saturated, or
-- with a limit stops there; a `nop` after `ret` is not reached
#guard (runE [.nop, .ret]).endless && !ok [.nop, .ret] && (runE [.nop]).state.ca0 == Bound.u64
#guard let e := runE [.ctrlOp .test, .nop] { cl0 := some 10 }
  !e.endless && !e.result.ok && e.state.ca0 == 10
#guard ok [.ret, .nop] && !(runE [.ret, .nop]).endless

/-! ## RGB opcodes -/

/-- A genesis context with `k` global values of type 9. -/
def globalsCtx (k : Nat) : VmContext :=
  let g : Genesis := { bg with globals := OrdMap.ofList [(⟨9⟩, List.replicate k default)] }
  { ctx with op := .genesis g }

-- `cng` stores its count in `a8`: 256 global values of a type make the store panic
#guard match exec (globalsCtx 256) ⟨"alu:test", 0⟩ {} (.cng ⟨9⟩ 0) with
  | .panic => true | _ => false
#guard (exec (globalsCtx 255) ⟨"alu:test", 0⟩ {} (.cng ⟨9⟩ 0)).state.a8 0 == some 255

/-- The PFA transfer signed by the issuer. -/
def signedCtx : VmContext :=
  ⟨pg.contractId, pfaMove.id, .transition (signedBy "issuer"), some (coin 7).txid, {},
    fun _ => none⟩

-- `vts` takes the issuer's key in each encoding `PublicKey::from_slice` reads
#guard (pubkeyEncodings "issuer").all fun pk =>
  match exec signedCtx ⟨"alu:test", 0⟩ (({} : VmState).setS 0 pk) (.vts 0) with
  | .next _ => true | _ => false

/-! ## A custom schema: a hash-locked asset -/

def gsLock : GlobalStateType := ⟨3000⟩
def msPreimage : MetaType := ⟨3001⟩

/-- Conservation and at most two outputs, in a library of its own (error 51). -/
def hlaHelper : Lib where
  id := "alu:hla-helper"
  code :=
    [ .put .a8 0 51, .svs osAsset, .test, .cns osAsset 1, .put .a16 2 3
    , .cmpOp (.ltA false .a16 1 2), .test, .ret ]

/-- Transfer: a routine compares the SHA-256 of the preimage with the lock (error 50), then
a call runs the helper library (error 52 where it is absent). -/
def hlaLib : Lib where
  id := "alu:hla"
  code :=
    [ .routine 12, .put .a8 0 52, .call ⟨hlaHelper.id, 0⟩, .ret
    , .put .a8 0 50, .put .a32 0 0, .ldc gsLock 0 0, .put .a16 0 0
    , .bytesOp (.extr 0 (.r .r256) 0 0), .ldm msPreimage 1, .digestOp (.sha256 1 1)
    , .cmpOp (.eqR false .r256 0 1), .test, .ret ]

def hla : Schema where
  name := "HashLockedAsset"
  metaTypes := OrdMap.ofList [(msPreimage, ⟨.bytes32, "preimage"⟩)]
  globalTypes := OrdMap.ofList
    [ (gsNominal, global .assetSpec "spec"), (gsTerms, global .contractTerms "terms")
    , (gsIssuedSupply, global .amount "issuedSupply"), (gsLock, global .bytes32 "lock") ]
  ownedTypes := OrdMap.ofList [(osAsset, asset)]
  genesis :=
    { globals := OrdMap.ofList
        [(gsNominal, .once), (gsTerms, .once), (gsIssuedSupply, .once), (gsLock, .once)]
      assignments := OrdMap.ofList [(osAsset, .onceOrMore)]
      validator := some niaGenesisSite }
  transitions := OrdMap.ofList
    [(tsTransfer, ⟨{ transferOf osAsset .onceOrMore (some ⟨hlaLib.id, 0⟩) with
        metadata := OrdSet.ofList [msPreimage] }, "transfer"⟩)]
  defaultAssignment := some osAsset

def hlaRules : SchemaRules := ⟨hla, [niaLib, hlaLib, hlaHelper]⟩

def preimage (s : String) : Bytes := (Bytes.ofString s ++ List.replicate 32 0).take 32
def hg : Genesis :=
  { schemaId := hla.schemaId, timestamp := 1713261744, chainNet := .bitcoinRegtest
    globals := OrdMap.ofList
      [ (gsNominal, [⟨.assetSpec spec⟩]), (gsTerms, [⟨.contractTerms terms⟩])
      , (gsIssuedSupply, [amt 10])
      , (gsLock, [⟨.bytes32 (aluDigest "sha256" (preimage "open") 32)⟩]) ]
    assignments := OrdMap.ofList [(osAsset, .fungible [(gseal 1, ⟨10⟩)])] }
def hcid : ContractId := hg.contractId

/-- Spend the genesis output, revealing `pre`, into outputs of `outs`. -/
def hlaMove (pre : String) (outs : List UInt64) : Transition :=
  { contractId := hcid, transitionType := tsTransfer
    inputs := OrdSet.ofList [⟨hg.id, osAsset, 0⟩]
    metadata := OrdMap.ofList [(msPreimage, ⟨.bytes32 (preimage pre)⟩)]
    assignments := OrdMap.ofList
      [(osAsset, .fungible (outs.zipIdx.map fun (a, i) => (wseal (i + 1), ⟨a⟩)))] }

def hlaCheck (rules : SchemaRules) (t : Transition) : Except ValidationError Status :=
  check rules hg [witness hcid [coin 1] [t]]

-- the rules reach the helper through the call site; without it, or with an unused library,
-- they are refused
#guard SchemaRules.make hla [niaLib, hlaLib, hlaHelper] matches .ok _
#guard SchemaRules.make hla [niaLib, hlaLib] matches .error (.scriptAbsent "alu:hla-helper")
#guard SchemaRules.make hla [niaLib, hlaLib, hlaHelper, udaLib] ==
  .error (.scriptExtraneous udaLib.id)
#guard SchemaRules.make nia [niaLib, hlaHelper] matches .error (.scriptExtraneous "alu:hla-helper")
-- the right preimage opens the lock: the genesis and a transfer of 5 + 5 validate
#guard check hlaRules hg [] matches .ok _
#guard hlaCheck hlaRules (hlaMove "open" [5, 5]) matches .ok _
-- another preimage fails the routine (error 50); three outputs or a sum other than the
-- input fail the helper (error 51)
#guard failsWith (hlaCheck hlaRules (hlaMove "shut" [5, 5])) (hlaMove "shut" [5, 5]).id 50
#guard failsWith (hlaCheck hlaRules (hlaMove "open" [4, 3, 3])) (hlaMove "open" [4, 3, 3]).id 51
#guard failsWith (hlaCheck hlaRules (hlaMove "open" [5, 4])) (hlaMove "open" [5, 4]).id 51
-- rules given without the helper: the call fails (error 52)
#guard failsWith (hlaCheck ⟨hla, [niaLib, hlaLib]⟩ (hlaMove "open" [5, 5]))
  (hlaMove "open" [5, 5]).id 52

end Rgb.Examples.AluVmScenarios
