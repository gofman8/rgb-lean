/-!
# Hex text

Hex as RGB and rgb-lib write and read it: lowercase digits out (`hex::encode`, `ToHex`),
digits of either case in (`hex::decode`, `FromHex`).
-/

namespace Rgb.Hex

/-- Lowercase hex digit of `n < 16`. -/
def digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Value of a hex digit, in either case. -/
def digitValue? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- An ASCII hex digit, in either case. -/
def isDigit (c : Char) : Bool := (digitValue? c).isSome

/-- A lowercase hex digit. -/
def isLowerDigit (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The low `width` hex digits of `n`, lowercase and zero-padded. -/
def ofNat (n width : Nat) : String :=
  String.ofList ((List.range width).reverse.map fun i => digit ((n >>> (4 * i)) % 16))

/-- Two lowercase hex digits of a byte. -/
def ofByte (b : UInt8) : String := ofNat b.toNat 2

/-- Lowercase hex of bytes (`hex::encode`). -/
def ofBytes (b : List UInt8) : String := String.join (b.map ofByte)

/-- Value of a nonempty string of hex digits of either case. -/
def toNat? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (fun acc c => (digitValue? c).map (acc * 16 + ·)) 0

/-- Rust's `{:?}` text of a character below U+0100, quotes included: escapes for NUL, tab,
CR, LF, backslash and quote, `\u{..}` for the characters Rust does not print. -/
def debugChar (c : Char) : String :=
  let n := c.toNat
  let body :=
    if n == 0 then "\\0" else if c == '\t' then "\\t" else if c == '\r' then "\\r"
    else if c == '\n' then "\\n" else if c == '\\' then "\\\\" else if c == '\'' then "\\'"
    else if n < 0x20 || (0x7F ≤ n && n ≤ 0xA0) || n == 0xAD then
      "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
    else c.toString
  "'" ++ body ++ "'"

/-- Bytes of hex text of either case (`hex::decode` on the UTF-8 bytes): an odd byte count, then
the first byte that is not a hex digit (read as a character), fail with `FromHexError`'s text. -/
def decode (s : String) : Except String (List UInt8) := do
  let bs := s.toUTF8.toList
  if bs.length % 2 != 0 then throw "Odd number of digits"
  let ds ← bs.zipIdx.mapM fun (b, i) =>
    match digitValue? (Char.ofNat b.toNat) with
    | some d => pure d
    | none => throw s!"Invalid character {debugChar (Char.ofNat b.toNat)} at position {i}"
  return pairs ds
where
  pairs : List Nat → List UInt8
    | h :: l :: rest => (16 * h + l).toUInt8 :: pairs rest
    | _ => []

/-- Bytes of hex text of either case; none where `decode` fails. -/
def toBytes? (s : String) : Option (List UInt8) := (decode s).toOption

end Rgb.Hex
