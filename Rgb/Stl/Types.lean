import Rgb.Bitcoin.Tx

/-!
# Standard types

The strict types that the standard schemas put into global and owned state
(`rgb-ops` `stl`, `rgb-invoicing` `amount`/`data`). Each type states its bounds
as a `valid` check. The strict-types check of consensus and of the contract builder
refuses a value that breaks them, so a consignment carrying such a value fails
validation. StrictDecode, which rgb-lib uses to read values, applies the same bounds
but takes any ASCII character as `AsciiPrintable` (`Charset.isAscii`).
-/

namespace Rgb

namespace Charset
def isAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAlphaNum (c : Char) : Bool := isAlpha c || isDigit c
def isAlphaSmall (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
/-- ASCII printable: space (0x20) to tilde (0x7E), the `AsciiPrintable` characters of the
strict-types check (consensus, the contract builder). -/
def isAsciiPrintable (c : Char) : Bool := 0x20 ≤ c.toNat && c.toNat ≤ 0x7E
/-- Any ASCII character (0x00 to 0x7F): what `AsciiPrintable::try_from(u8)` accepts, so a
string built from text and a value read with StrictDecode (rgb-lib) may hold a control
character. -/
def isAscii (c : Char) : Bool := c.toNat < 0x80
/-- Characters allowed after the first one in a media type name (`MimeChar`). -/
def isMimeChar (c : Char) : Bool :=
  isAlphaSmall c || isDigit c || "!#$&-^_.+".toList.contains c
end Charset

/-- Text of the `InvalidRString` length error (`Confinement`). -/
def invalidLength : String := "string has invalid length."

/-- `RString::try_from` on text: the first character, the others, then the length, each
failing with the text of `InvalidRString`. The classes are ASCII-only, so the position of a
character that fails is also its byte position. -/
def rstringCheck (first rest : Char → Bool) (min max : Nat) (s : String) : Except String Unit :=
  match s.toList with
  | [] => if min == 0 then .ok () else .error "must contain at least one character."
  | c :: cs =>
    if !first c then .error s!"string '{s}' must not start with character '{c}'."
    else match (cs.zipIdx 1).find? (!rest ·.1) with
      | some (ch, i) => .error s!"string '{s}' contains invalid character '{ch}' at position {i}."
      | none =>
        if min ≤ cs.length + 1 && cs.length + 1 ≤ max then .ok () else .error invalidLength

/-- `RString<First, Rest, MIN, MAX>` within its bounds: character classes and length bounds in
characters. -/
def rstringValid (first rest : Char → Bool) (min max : Nat) (s : String) : Bool :=
  (rstringCheck first rest min max s).toBool

/-- UTF-8 length in bytes (Rust `String::len`). -/
def utf8Len (s : String) : Nat := s.utf8ByteSize

/-- Asset ticker: a letter, then letters or digits; 1 to 8 chars. Compared ignoring case. -/
structure Ticker where
  s : String
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- `Ticker::try_from` on text; decoding applies the same rules. -/
def Ticker.check (s : String) : Except String Unit :=
  rstringCheck Charset.isAlpha Charset.isAlphaNum 1 8 s

def Ticker.valid (t : Ticker) : Bool := (Ticker.check t.s).toBool
/-- Tickers are equal when their upper-case forms are equal. -/
def Ticker.sameAs (a b : Ticker) : Bool := a.s.toUpper == b.s.toUpper

/-- Unicode ticker of a BFA asset: 1 to 8 Unicode characters (counted as characters). -/
structure UnicodeTicker where
  s : String
  deriving DecidableEq, Hashable, Repr, Inhabited

def UnicodeTicker.valid (t : UnicodeTicker) : Bool := 1 ≤ t.s.length && t.s.length ≤ 8

/-- Contract article (CFA): a letter, then letters or digits; 1 to 32 chars. -/
structure Article where
  s : String
  deriving DecidableEq, Hashable, Repr, Inhabited

def Article.valid (a : Article) : Bool := rstringValid Charset.isAlpha Charset.isAlphaNum 1 32 a.s

/-- Asset name: `AsciiPrintable` characters, 1 to 40 chars. -/
structure Name where
  s : String
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- `printable` is the `AsciiPrintable` class: `isAsciiPrintable` in the strict-types check,
`isAscii` in StrictDecode. -/
def Name.valid (n : Name) (printable : Char → Bool := Charset.isAsciiPrintable) : Bool :=
  rstringValid printable printable 1 40 n.s

/-- `Name::try_from` on text, which StrictDecode applies to bytes: any ASCII character passes,
so a control character passes here and fails the strict-types check (`Name.valid`). -/
def Name.check (s : String) : Except String Unit :=
  rstringCheck Charset.isAscii Charset.isAscii 1 40 s

/-- Free text details: any Unicode, 1 to 255 UTF-8 bytes (`NonEmptyString<U8>`). -/
structure Details where
  s : String
  deriving DecidableEq, Hashable, Repr, Inhabited

def Details.valid (d : Details) : Bool := 1 ≤ utf8Len d.s && utf8Len d.s ≤ Bound.u8

/-- `Details::from_str`: only the length can fail. -/
def Details.check (s : String) : Except String Unit :=
  if (Details.mk s).valid then .ok () else .error invalidLength

/-- Decimal precision of an amount: 10^n atoms make one unit, n = 0..18. -/
inductive Precision where
  | indivisible | deci | centi | milli | deciMilli | centiMilli | micro | deciMicro
  | centiMicro | nano | deciNano | centiNano | pico | deciPico | centiPico | femto
  | deciFemto | centiFemto | atto
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace Precision
def all : List Precision :=
  [indivisible, deci, centi, milli, deciMilli, centiMilli, micro, deciMicro, centiMicro, nano,
    deciNano, centiNano, pico, deciPico, centiPico, femto, deciFemto, centiFemto, atto]

/-- Number of decimal digits (the wire value). -/
def decimals (p : Precision) : Nat := (all.idxOf? p).getD 0

/-- The precision with `n` decimals, for `n ≤ 18`. -/
def ofNat? (n : Nat) : Option Precision := all[n]?

/-- Atoms in one unit. -/
def multiplier (p : Precision) : Nat := 10 ^ p.decimals
end Precision

/-- Ricardian contract text (`SmallString`: up to 65535 UTF-8 bytes). -/
structure RicardianContract where
  text : String
  deriving DecidableEq, Hashable, Repr, Inhabited

def RicardianContract.valid (r : RicardianContract) : Bool := utf8Len r.text ≤ Bound.u16

/-- Media type `type/subtype; charset=...`; each name: a lowercase letter, then
lowercase letters, digits or `!#$&-^_.+`; 1 to 64 chars. -/
structure MediaType where
  ty : String
  subtype : Option String
  charset : Option String
  deriving DecidableEq, Hashable, Repr, Inhabited

def MediaType.regNameValid (s : String) : Bool :=
  rstringValid Charset.isAlphaSmall Charset.isMimeChar 1 64 s

def MediaType.valid (m : MediaType) : Bool :=
  regNameValid m.ty && (m.subtype.map regNameValid).getD true && (m.charset.map regNameValid).getD true

/-- How rgb-ops prints a media type (`Display`): `type/subtype`, `type/*`; never the charset. -/
def MediaType.text (m : MediaType) : String := m.ty ++ "/" ++ m.subtype.getD "*"

/-- `MediaType::with`: the text before the first `/` and the subtype after it, none for `*`. -/
def MediaType.ofText (s : String) : MediaType :=
  match s.splitOn "/" with
  | ty :: rest =>
    let sub := "/".intercalate rest
    { ty, subtype := if sub == "*" then none else some sub, charset := none }
  | [] => { ty := s, subtype := none, charset := none }

/-- Off-chain file referenced by its 32-byte digest (`Bytes32`). -/
structure Attachment where
  ty : MediaType
  digest : Bytes
  deriving DecidableEq, Hashable, Repr, Inhabited

def Attachment.valid (a : Attachment) : Bool := a.ty.valid && a.digest.length == 32

/-- Contract terms: the Ricardian text and an optional attached file. -/
structure ContractTerms where
  text : RicardianContract
  media : Option Attachment
  deriving DecidableEq, Hashable, Repr, Inhabited

def ContractTerms.valid (t : ContractTerms) : Bool :=
  t.text.valid && (t.media.map Attachment.valid).getD true

/-- Media embedded in the contract (`SmallBlob` data). -/
structure EmbeddedMedia where
  ty : MediaType
  data : Bytes
  deriving DecidableEq, Hashable, Repr, Inhabited

def EmbeddedMedia.valid (m : EmbeddedMedia) : Bool := m.ty.valid && m.data.length ≤ Bound.u16

/-- Proof that an output holds reserves backing the asset. -/
structure ProofOfReserves where
  utxo : Outpoint
  proof : Bytes
  deriving DecidableEq, Hashable, Repr, Inhabited

def ProofOfReserves.valid (p : ProofOfReserves) : Bool := p.proof.length ≤ Bound.u16

/-- Asset spec of fungible contracts: ticker, name, details and precision. -/
structure AssetSpec where
  ticker : Ticker
  name : Name
  details : Option Details
  precision : Precision
  deriving DecidableEq, Hashable, Repr, Inhabited

def AssetSpec.valid (s : AssetSpec) (printable : Char → Bool := Charset.isAsciiPrintable) : Bool :=
  s.ticker.valid && s.name.valid printable && (s.details.map Details.valid).getD true

/-- Contract spec of collectible contracts: article, name, details and precision. -/
structure ContractSpec where
  article : Option Article
  name : Name
  details : Option Details
  precision : Precision
  deriving DecidableEq, Hashable, Repr, Inhabited

def ContractSpec.valid (s : ContractSpec) (printable : Char → Bool := Charset.isAsciiPrintable) :
    Bool :=
  (s.article.map Article.valid).getD true && s.name.valid printable &&
  (s.details.map Details.valid).getD true

/-- Index of a token of a unique-asset contract. -/
structure TokenIndex where
  v : UInt32
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Data of one non-fungible token (UDA): up to 20 attachments keyed by `u8`, in key order
(a `BTreeMap`). -/
structure TokenData where
  index : TokenIndex
  ticker : Option Ticker := none
  name : Option Name := none
  details : Option Details := none
  preview : Option EmbeddedMedia := none
  media : Option Attachment := none
  attachments : List (UInt8 × Attachment) := []
  reserves : Option ProofOfReserves := none
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Keys in strictly ascending order, as decoding a map requires. -/
def keysAscending : List UInt8 → Bool
  | a :: b :: rest => a < b && keysAscending (b :: rest)
  | _ => true

def TokenData.valid (t : TokenData) (printable : Char → Bool := Charset.isAsciiPrintable) : Bool :=
  (t.ticker.map Ticker.valid).getD true && (t.name.map (·.valid printable)).getD true &&
  (t.details.map Details.valid).getD true && (t.preview.map EmbeddedMedia.valid).getD true &&
  (t.media.map Attachment.valid).getD true && t.attachments.length ≤ 20 &&
  keysAscending (t.attachments.map (·.1)) &&
  t.attachments.all (·.2.valid) && (t.reserves.map ProofOfReserves.valid).getD true

/-- URL of a reject list: `AsciiPrintable` characters, 1 to 8000 chars. -/
structure RejectListUrl where
  s : String
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- `printable` as in `Name.valid`. -/
def RejectListUrl.valid (u : RejectListUrl)
    (printable : Char → Bool := Charset.isAsciiPrintable) : Bool :=
  rstringValid printable printable 1 8000 u.s

/-- `RejectListUrl::try_from` on text: as `Name.check`, a control character passes here. -/
def RejectListUrl.check (s : String) : Except String Unit :=
  rstringCheck Charset.isAscii Charset.isAscii 1 8000 s

/-- 20-byte EVM account or contract address. -/
structure EvmAddress where
  bytes : Bytes
  deriving DecidableEq, Hashable, Repr, Inhabited

def EvmAddress.valid (a : EvmAddress) : Bool := a.bytes.length == 20

/-- A contract on an EVM chain, by EIP-155 chain id and address. -/
structure EvmContract where
  chainId : UInt64
  address : EvmAddress
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Where a bridged asset's bridge contract lives. -/
inductive BridgeLocation where
  | evm (c : EvmContract)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Where a reject list is published. -/
inductive RejectListLocation where
  | url (u : RejectListUrl)
  | evm (c : EvmContract)
  deriving DecidableEq, Hashable, Repr, Inhabited

def RejectListLocation.valid (l : RejectListLocation)
    (printable : Char → Bool := Charset.isAsciiPrintable) : Bool :=
  match l with
  | .url u => u.valid printable
  | .evm c => c.address.valid

/-- Block number on the bridged chain. -/
structure BlockNumber where
  v : UInt64
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- 32-byte commitment to the reason for a burn. -/
structure BurnReason where
  bytes : Bytes
  deriving DecidableEq, Hashable, Repr, Inhabited

def BurnReason.valid (r : BurnReason) : Bool := r.bytes.length == 32

/-- Proofs attached to a burn (`SmallOrdSet<ProofOfReserves>`). No value passes the strict-types
check, which refuses a struct as a set element (`is_valid_collection_key`), even in an empty
set; StrictDecode reads one (`ProofOfReserves.setDecodes`). -/
structure BurnMeta where
  burnProofs : List ProofOfReserves
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Reserves attached to an issuance; read as `BurnMeta` is. -/
structure IssueMeta where
  reserves : List ProofOfReserves
  deriving DecidableEq, Hashable, Repr, Inhabited

/-! ## Strict-encoded sizes -/

namespace StrictLen
/-- A string or blob: a length prefix as wide as its maximum needs (`write_raw_len`), then
its bytes. -/
def prefixed (max len : Nat) : Nat :=
  (if max ≤ Bound.u8 then 1 else if max ≤ Bound.u16 then 2 else if max ≤ Bound.u24 then 3
   else if max ≤ Bound.u32 then 4 else 8) + len
/-- An optional value: a tag byte, then the value. -/
def opt {α : Type} (f : α → Nat) : Option α → Nat
  | none => 1
  | some a => 1 + f a
/-- A string of at most 255 bytes (`Tiny*`). -/
def tiny (s : String) : Nat := prefixed Bound.u8 (utf8Len s)
end StrictLen

section
open StrictLen

def MediaType.strictLen (m : MediaType) : Nat := tiny m.ty + opt tiny m.subtype + opt tiny m.charset

def Attachment.strictLen (a : Attachment) : Nat := a.ty.strictLen + 32

def ContractTerms.strictLen (t : ContractTerms) : Nat :=
  prefixed Bound.u16 (utf8Len t.text.text) + opt Attachment.strictLen t.media

def EmbeddedMedia.strictLen (m : EmbeddedMedia) : Nat :=
  m.ty.strictLen + prefixed Bound.u16 m.data.length

/-- The outpoint takes 36 bytes: txid and `u32` vout. -/
def ProofOfReserves.strictLen (p : ProofOfReserves) : Nat :=
  36 + prefixed Bound.u16 p.proof.length

/-- The attachment map takes a count byte, then a key byte and an attachment per entry. -/
def TokenData.strictLen (t : TokenData) : Nat :=
  4 + opt (tiny ·.s) t.ticker + opt (tiny ·.s) t.name + opt (tiny ·.s) t.details
    + opt EmbeddedMedia.strictLen t.preview + opt Attachment.strictLen t.media
    + 1 + (t.attachments.map (1 + ·.2.strictLen)).sum + opt ProofOfReserves.strictLen t.reserves

end

/-- Rust's order of reserve proofs (derived `Ord`): by outpoint, then by proof bytes. -/
def ProofOfReserves.lt (a b : ProofOfReserves) : Bool :=
  match compare a.utxo b.utxo with
  | .lt => true
  | .gt => false
  | .eq => decide (a.proof < b.proof)

/-- Proofs in strictly ascending order. -/
def ProofOfReserves.ascending : List ProofOfReserves → Bool
  | a :: b :: rest => a.lt b && ascending (b :: rest)
  | _ => true

/-- A `SmallOrdSet<ProofOfReserves>` as StrictDecode reads it: proofs in strictly ascending
order after a two-byte count, in a value that fits a `SmallBlob`. -/
def ProofOfReserves.setDecodes (ps : List ProofOfReserves) : Bool :=
  ascending ps && 2 + (ps.map (·.strictLen)).sum ≤ Bound.u16

/-! ## Encodings: a value commits to each of its fields -/

/-- Field encodings in order, length-prefixed. -/
def encFields (parts : List String) : String := encField (String.join parts)

instance : Encode Ticker := ⟨fun t => encode t.s⟩
instance : Encode UnicodeTicker := ⟨fun t => encode t.s⟩
instance : Encode Article := ⟨fun a => encode a.s⟩
instance : Encode Name := ⟨fun n => encode n.s⟩
instance : Encode Details := ⟨fun d => encode d.s⟩
instance : Encode Precision := ⟨fun p => encode p.decimals⟩
instance : Encode RicardianContract := ⟨fun r => encode r.text⟩
instance : Encode MediaType :=
  ⟨fun m => encFields [encode m.ty, encode m.subtype, encode m.charset]⟩
instance : Encode Attachment := ⟨fun a => encFields [encode a.ty, encode a.digest]⟩
instance : Encode ContractTerms := ⟨fun t => encFields [encode t.text, encode t.media]⟩
instance : Encode EmbeddedMedia := ⟨fun m => encFields [encode m.ty, encode m.data]⟩
instance : Encode ProofOfReserves := ⟨fun p => encFields [encode p.utxo, encode p.proof]⟩
instance : Encode AssetSpec :=
  ⟨fun s => encFields [encode s.ticker, encode s.name, encode s.details, encode s.precision]⟩
instance : Encode ContractSpec :=
  ⟨fun s => encFields [encode s.article, encode s.name, encode s.details, encode s.precision]⟩
instance : Encode TokenIndex := ⟨fun i => encode i.v⟩
instance : Encode TokenData := ⟨fun t => encFields [encode t.index, encode t.ticker,
  encode t.name, encode t.details, encode t.preview, encode t.media, encode t.attachments,
  encode t.reserves]⟩
instance : Encode RejectListUrl := ⟨fun u => encode u.s⟩
instance : Encode EvmAddress := ⟨fun a => encode a.bytes⟩
instance : Encode EvmContract := ⟨fun c => encFields [encode c.chainId, encode c.address]⟩
instance : Encode BridgeLocation := ⟨fun | .evm c => encFields [encode (0 : Nat), encode c]⟩
instance : Encode RejectListLocation := ⟨fun
  | .url u => encFields [encode (0 : Nat), encode u]
  | .evm c => encFields [encode (1 : Nat), encode c]⟩
instance : Encode BlockNumber := ⟨fun b => encode b.v⟩
instance : Encode BurnReason := ⟨fun r => encode r.bytes⟩
instance : Encode BurnMeta := ⟨fun m => encode m.burnProofs⟩
instance : Encode IssueMeta := ⟨fun m => encode m.reserves⟩

end Rgb
