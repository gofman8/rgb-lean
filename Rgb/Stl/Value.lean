import Rgb.Stl.Types

/-!
# Strict values

Structured state and metadata hold strict-encoded data of a semantic type that
the schema names by its `SemId`. The model represents a value as one of the
standard types, tagged with its semantic type. `conforms` is the strict-types check
of consensus and of the contract builder: the right type and every bound of that
type. `decodes` is StrictDecode, which rgb-lib uses to read genesis globals.
-/

namespace Rgb

/-- Semantic type ids of the standard types (`SemId`). -/
inductive SemId where
  | assetSpec
  | contractSpec
  | contractTerms
  | amount
  | details
  | name
  | ticker
  | unicodeTicker
  | precision
  | tokenData
  | tokenIndex
  /-- UDA owned state: a token index and the owned fraction. -/
  | allocation
  | rejectListUrl
  | rejectListLocation
  | bridgeLocation
  | evmContract
  | blockNumber
  | burnReason
  | burnMeta
  | issueMeta
  /-- An operation id stored as data. -/
  | opId
  /-- A contract id stored as data (`RGBCommit.ContractId`: contract links). -/
  | contractId
  /-- CFA article. -/
  | article
  /-- UDA attachment type: id and name. -/
  | attachmentType
  /-- A 32-byte hash stored as data. -/
  | bytes32
  /-- A compressed secp256k1 public key (33 bytes). -/
  | pubkey
  /-- A 64-byte signature. -/
  | signature
  /-- Any other type, by name: values carry raw bytes. -/
  | other (name : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A value of a standard type. -/
inductive StrictValue where
  | assetSpec (v : AssetSpec)
  | contractSpec (v : ContractSpec)
  | contractTerms (v : ContractTerms)
  | amount (v : UInt64)
  | details (v : Details)
  | name (v : Name)
  | ticker (v : Ticker)
  | unicodeTicker (v : UnicodeTicker)
  | precision (v : Precision)
  | tokenData (v : TokenData)
  | tokenIndex (v : TokenIndex)
  | allocation (index : TokenIndex) (fraction : UInt64)
  | rejectListUrl (v : RejectListUrl)
  | rejectListLocation (v : RejectListLocation)
  | bridgeLocation (v : BridgeLocation)
  | evmContract (v : EvmContract)
  | blockNumber (v : BlockNumber)
  | burnReason (v : BurnReason)
  | burnMeta (v : BurnMeta)
  | issueMeta (v : IssueMeta)
  | opId (v : Digest)
  | contractId (v : Digest)
  | article (v : Article)
  | attachmentType (id : UInt8) (name : String)
  | bytes32 (v : Bytes)
  | pubkey (v : Bytes)
  | signature (v : Bytes)
  | raw (sem : String) (bytes : Bytes)
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace StrictValue

/-- The semantic type of a value. -/
def semId : StrictValue → SemId
  | assetSpec _ => .assetSpec | contractSpec _ => .contractSpec
  | contractTerms _ => .contractTerms | amount _ => .amount | details _ => .details
  | name _ => .name | ticker _ => .ticker | unicodeTicker _ => .unicodeTicker
  | precision _ => .precision | tokenData _ => .tokenData | tokenIndex _ => .tokenIndex
  | allocation _ _ => .allocation | rejectListUrl _ => .rejectListUrl
  | rejectListLocation _ => .rejectListLocation | bridgeLocation _ => .bridgeLocation
  | evmContract _ => .evmContract | blockNumber _ => .blockNumber
  | burnReason _ => .burnReason | burnMeta _ => .burnMeta | issueMeta _ => .issueMeta
  | opId _ => .opId | contractId _ => .contractId | article _ => .article
  | attachmentType _ _ => .attachmentType | bytes32 _ => .bytes32 | pubkey _ => .pubkey
  | signature _ => .signature | raw n _ => .other n

/-- Every bound of the value's type holds (what the strict-types check enforces), and its strict
encoding fits the `SmallBlob` of a state or metadata value: only terms and token data can
pass `Bound.u16` bytes while their fields keep their bounds. -/
def wellFormed : StrictValue → Bool
  | assetSpec v => v.valid
  | contractSpec v => v.valid
  | contractTerms v => v.valid && v.strictLen ≤ Bound.u16
  | details v => v.valid
  | name v => v.valid
  | ticker v => v.valid
  | unicodeTicker v => v.valid
  | tokenData v => v.valid && v.strictLen ≤ Bound.u16
  | rejectListUrl v => v.valid
  | rejectListLocation v => v.valid
  | bridgeLocation (.evm c) => c.address.valid
  | evmContract c => c.address.valid
  | burnReason v => v.valid
  | article v => v.valid
  | attachmentType _ n => 1 ≤ n.length && n.length ≤ 20 && n.toList.all Charset.isAsciiPrintable
  -- sets of a struct, which strict types refuse
  | burnMeta _ | issueMeta _ => false
  | bytes32 b => b.length == 32
  | pubkey b => b.length == 33
  | signature b => b.length == 64
  | raw _ b => b.length ≤ Bound.u16
  | _ => true

/-- The value passes the strict-types check as `sem`. -/
def conforms (v : StrictValue) (sem : SemId) : Bool := v.semId == sem && v.wellFormed

/-- StrictDecode (`from_strict_serialized`): as `wellFormed`, but `AsciiPrintable` takes any
ASCII character and a set of reserve proofs decodes when its proofs ascend. -/
def decodes (v : StrictValue) : Bool :=
  match v with
  | assetSpec s => s.valid Charset.isAscii
  | contractSpec s => s.valid Charset.isAscii
  | name n => n.valid Charset.isAscii
  | tokenData t => t.valid Charset.isAscii && t.strictLen ≤ Bound.u16
  | rejectListUrl u => u.valid Charset.isAscii
  | rejectListLocation l => l.valid Charset.isAscii
  | attachmentType _ n => 1 ≤ n.length && n.length ≤ 20 && n.toList.all Charset.isAscii
  | burnMeta m => ProofOfReserves.setDecodes m.burnProofs
  | issueMeta m => ProofOfReserves.setDecodes m.reserves
  | _ => v.wellFormed

def asAmount? : StrictValue → Option UInt64
  | amount v => some v
  | _ => none

section
open StrictLen

/-- The size of a value's strict encoding: strings and collections after a length prefix as wide
as their maximum needs, an option after a tag byte, fixed arrays and integers in place. -/
def strictLen : StrictValue → Nat
  | assetSpec v => tiny v.ticker.s + tiny v.name.s + opt (tiny ·.s) v.details + 1
  | contractSpec v => opt (tiny ·.s) v.article + tiny v.name.s + opt (tiny ·.s) v.details + 1
  | contractTerms v => v.strictLen
  | amount _ => 8
  | details v => tiny v.s
  | name v => tiny v.s
  | ticker v => tiny v.s
  | unicodeTicker v => tiny v.s
  | precision _ => 1
  | tokenData v => v.strictLen
  | tokenIndex _ => 4
  | allocation _ _ => 12
  | rejectListUrl v => prefixed Bound.u16 (utf8Len v.s)
  | rejectListLocation (.url u) => 1 + prefixed Bound.u16 (utf8Len u.s)
  | rejectListLocation (.evm c) => 1 + 8 + c.address.bytes.length
  | bridgeLocation (.evm c) => 1 + 8 + c.address.bytes.length
  | evmContract c => 8 + c.address.bytes.length
  | blockNumber _ => 8
  | burnReason v => v.bytes.length
  | burnMeta v => prefixed Bound.u16 (v.burnProofs.map ProofOfReserves.strictLen).sum
  | issueMeta v => prefixed Bound.u16 (v.reserves.map ProofOfReserves.strictLen).sum
  | opId _ | contractId _ => 32
  | article v => tiny v.s
  | attachmentType _ n => 1 + tiny n
  | bytes32 b | pubkey b | signature b | raw _ b => b.length

end

/-- Strict encoding of the values scripts read as numbers or keys; other values
encode to their text form, which no standard script reads byte by byte. -/
def toBytes : StrictValue → Bytes
  | amount v => Bytes.le v.toNat 8
  | blockNumber v => Bytes.le v.v.toNat 8
  | allocation i f => Bytes.le i.v.toNat 4 ++ Bytes.le f.toNat 8
  | tokenData t => Bytes.le t.index.v.toNat 4 ++ Bytes.ofString (reprStr t)
  | tokenIndex i => Bytes.le i.v.toNat 4
  | pubkey b => b
  | bytes32 b => b
  | v => Bytes.ofString (reprStr v)

/-- A value commits to its type and every field: ids inside it commit whole (`encode`). -/
instance : Encode StrictValue := ⟨fun v =>
  let t (n : Nat) (parts : List String) : String := encFields (encode n :: parts)
  match v with
  | assetSpec v => t 0 [encode v] | contractSpec v => t 1 [encode v]
  | contractTerms v => t 2 [encode v] | amount v => t 3 [encode v] | details v => t 4 [encode v]
  | name v => t 5 [encode v] | ticker v => t 6 [encode v] | unicodeTicker v => t 7 [encode v]
  | precision v => t 8 [encode v] | tokenData v => t 9 [encode v] | tokenIndex v => t 10 [encode v]
  | allocation i f => t 11 [encode i, encode f] | rejectListUrl v => t 12 [encode v]
  | rejectListLocation v => t 13 [encode v] | bridgeLocation v => t 14 [encode v]
  | evmContract v => t 15 [encode v] | blockNumber v => t 16 [encode v]
  | burnReason v => t 17 [encode v] | burnMeta v => t 18 [encode v] | issueMeta v => t 19 [encode v]
  | opId v => t 20 [encode v] | contractId v => t 21 [encode v] | article v => t 22 [encode v]
  | attachmentType i n => t 23 [encode i, encode n] | bytes32 v => t 24 [encode v]
  | pubkey v => t 25 [encode v] | signature v => t 26 [encode v]
  | raw s b => t 27 [encode s, encode b]⟩

end StrictValue

end Rgb
