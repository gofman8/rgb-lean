import Rgb.Ops.Stock
import Rgb.Lib.RejectList

/-!
# Container files, ASCII armor, schema definitions and legacy consignments

RGB keeps schema definitions and consignments in files (`rgb-ops` `containers::file`): the
bytes `RGB\0`, three magic bytes naming the container and its strict encoding, followed by a
JSON validation status for a validated consignment. The same data travels as text in an ASCII
armor (`rgb-ascii-armor`): a plate, headers with the container's id, a SHA-256 checksum and
base85 lines of the data.

The model does not strict-encode: the data after the magic bytes, and the base85 lines of an
armor, hold what they decode to (`StrictData`), or bytes that decode as no container. Ids in
headers are the model's id texts and the checksum is the model's 64-bit hash of the data in
64 hex digits.

Consignments of the legacy V0 layout carry bare txids, terminals and their schema, types and
scripts; converting one to V1 resolves the txids and drops the rest.
-/

namespace Rgb

/-! ## Legacy V0 consignments -/

/-- The witness of a V0 bundle: a txid or the transaction (`PubWitness`). -/
inductive PubWitness where
  | txid (t : Txid)
  | tx (t : Tx)
  deriving DecidableEq, Repr, Inhabited

structure WitnessBundleV0 where
  pubWitness : PubWitness
  anchor : Anchor
  bundle : TransitionBundle
  deriving DecidableEq, Repr, Inhabited

/-- A V0 consignment (`ConsignmentV0`): concealed terminals, the schema with its type system
(as the semantic types it holds) and scripts. -/
structure ConsignmentV0 where
  transfer : Bool
  terminals : OrdMap BundleId (List SecretSeal) := {}
  genesis : Genesis
  bundles : List WitnessBundleV0 := []
  schema : Schema
  types : List SemId := []
  scripts : List Lib := []
  deriving DecidableEq, Repr, Inhabited

/-- Why a V0 consignment does not convert (`IntoV1Error`). -/
inductive IntoV1Error where
  | noResolver (t : Txid)
  | unresolved (t : Txid)
  | resolver (e : WitnessResolverError)
  deriving DecidableEq, Repr

/-- `PubWitness::into_v1`: a bare txid is resolved. -/
def PubWitness.intoV1 (w : PubWitness) (r : Option Resolver) : Except IntoV1Error Tx :=
  match w, r with
  | .tx t, _ => .ok t
  | .txid t, none => .error (.noResolver t)
  | .txid t, some r => match r.resolveWitness t with
    | .error e => .error (.resolver e)
    | .ok .unresolved => .error (.unresolved t)
    | .ok (.resolved t' _) => .ok t'

/-- `ConsignmentV0::into_v1`: bundles with their transactions and no SPV proofs; terminals,
schema, types and scripts are dropped. -/
def ConsignmentV0.intoV1 (c : ConsignmentV0) (r : Option Resolver) :
    Except IntoV1Error Consignment := do
  let bundles ← c.bundles.mapM fun b => do
    let tx ← b.pubWitness.intoV1 r
    return ({ tx, anchor := b.anchor, bundle := b.bundle } : WitnessBundle)
  return { transfer := c.transfer, genesis := c.genesis, bundles }

/-- `IntoV1Error`'s text. -/
def IntoV1Error.text : IntoV1Error → String
  | .noResolver t => s!"no resolver provided for bare Txid {t}"
  | .unresolved t => s!"witness {t} could not be resolved"
  | .resolver e => e.message

/-! ## The legacy V0 store

The legacy store keeps the stash, its state and its indexes in three strict-encoded files
(`persistence/legacy.rs`), which are only read to migrate them to the SQLite store. -/

/-- A V0 seal witness (`SealWitnessV0`): the witness as a txid or a transaction, the MPC block
and the DBC proof. -/
structure SealWitnessV0 where
  pubWitness : PubWitness
  merkleBlock : Mpc.MerkleBlock
  dbcProof : DbcProof
  deriving DecidableEq, Repr, Inhabited

/-- `SealWitnessV0::into_v1`: a bare txid is resolved; no SPV proof. -/
def SealWitnessV0.intoV1 (w : SealWitnessV0) (r : Option Resolver) :
    Except IntoV1Error SealWitness := do
  return { tx := ← w.pubWitness.intoV1 r, mpcBlock := w.merkleBlock, dbcProof := w.dbcProof }

/-- `stash.dat` (`MemStashV0`), by contract, bundle and txid; its schemata, AluVM libraries and
type system are left out. -/
structure MemStashV0 where
  geneses : List (ContractId × Genesis) := []
  bundles : List (BundleId × TransitionBundle) := []
  witnesses : List (Txid × SealWitnessV0) := []
  secretSeals : List GraphSeal := []
  deriving DecidableEq, Repr, Inhabited

/-- The state of a contract in `state.dat` (`UnfilteredContractState`): its global values with
their operation's order, and its rights, fungible and structured allocations, each with its
seal resolved. -/
structure ContractStateV0 where
  globals : List (GlobalStateType × GlobalEntry) := []
  rights : List OutputAssignment := []
  fungibles : List OutputAssignment := []
  data : List OutputAssignment := []
  deriving DecidableEq, Repr, Inhabited

/-- `state.dat` (`MemStateV0`). -/
structure MemStateV0 where
  witnesses : List (Txid × WitnessOrd) := []
  invalidOps : List OpId := []
  contracts : List (ContractId × ContractStateV0) := []
  deriving DecidableEq, Repr, Inhabited

/-- `index.dat` (`MemIndexV0`): operations to bundles, bundles to contracts and witnesses, the
opouts on each output by contract, and the opouts of each secret seal (`terminal_index`); the
children index and the public opouts are left out. -/
structure MemIndexV0 where
  opBundle : List (OpId × BundleId) := []
  bundleContract : List (BundleId × ContractId) := []
  bundleWitness : List (BundleId × List Txid) := []
  outpointOpouts : List (ContractId × List (Outpoint × List Opout)) := []
  terminals : List (SecretSeal × List Opout) := []
  deriving DecidableEq, Repr, Inhabited

/-! ## Files -/

/-- What strict-encoded data decodes to. -/
inductive StrictData where
  | schemaDef (d : SchemaDefinition)
  | consignment (c : Consignment)
  | consignmentV0 (c : ConsignmentV0)
  /-- The files of the legacy V0 store. -/
  | stashV0 (s : MemStashV0)
  | stateV0 (s : MemStateV0)
  | indexV0 (i : MemIndexV0)
  /-- Bytes that decode as no container. -/
  | other (b : Bytes)
  deriving DecidableEq, Repr, Inhabited

/-- The checksum of the data (`Check-SHA256`): the model's hash of it in 64 hex digits. -/
def StrictData.checksum (d : StrictData) : String :=
  Hex.ofNat (Digest.of "sha256" [reprStr d]).fingerprint.toNat 64

/-- The bytes every container file starts with (`RGB\0`). -/
def rgbFilePrefix : Bytes := [0x52, 0x47, 0x42, 0x00]

/-- Container kinds of files. -/
inductive FileKind where
  | schemaDef
  | contract
  | transfer
  | validContract
  | validTransfer
  deriving DecidableEq, Repr

def FileKind.magic : FileKind → String
  | .schemaDef => "SD2"
  | .contract => "CON"
  | .transfer => "TFR"
  | .validContract => "VCO"
  | .validTransfer => "VTF"

/-- A container file: the bytes before the data, the data, and the JSON status after it when
that parses. -/
structure ContainerFile where
  head : Bytes
  data : StrictData
  status : Option Status := none
  deriving DecidableEq, Repr

/-! ## ASCII armor -/

/-- Why an armor does not parse (`ArmorParseError`); the data is base85, so `base64` is never
raised, and neither is `unrecognizedHeader`. -/
inductive ArmorParseError where
  | invalidHeaderFormat (line : String)
  | invalidHeaderParam (title param : String)
  | wrongStructure
  | base85
  | base64
  | nonEmptyChecksumParams
  | multipleChecksums
  | unparsableChecksum
  | mismatchedChecksum
  | unrecognizedHeader (title : String)
  deriving DecidableEq, Repr

/-- Why an armored container does not load (`StrictArmorError`); `tooLarge` (data past 16 MiB)
is never raised. -/
inductive StrictArmorError where
  | missedId
  | multipleIds
  | invalidId (text : String)
  | mismatchedId (actual expected : String)
  | deserialize
  | tooLarge
  | armor (e : ArmorParseError)
  deriving DecidableEq, Repr

/-- Why an armored consignment does not parse (`ConsignmentParseError`). -/
inductive ConsignmentParseError where
  | armor (e : StrictArmorError)
  /-- A contract where a transfer is asked for, or the other way round. -/
  | type
  deriving DecidableEq, Repr

/-- Why a container file does not load (`LoadError`); decoding errors carry no detail. -/
inductive LoadError where
  | invalidMagic
  | decode
  | armor (e : StrictArmorError)
  | json
  deriving DecidableEq, Repr

/-- An armor header: a title, its values and parameters (`ArmorHeader`). -/
structure ArmorHeader where
  title : String
  values : List String
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- One value on the title's line; several on lines of their own. -/
instance : ToString ArmorHeader := ⟨fun h =>
  let pfx := if h.values.length == 1 then " " else "\n\t"
  s!"{h.title}:{pfx}" ++ ",\n\t".intercalate h.values ++
    String.join (h.params.map fun (n, v) => s!";\n\t{n}={v}")⟩

/-- `ArmorHeader::from_str`: title before the first `:`, values split at `,` before the first
`;`, parameters after it, each split at the first `=` of the whole line. -/
def ArmorHeader.parse (s : String) : Except ArmorParseError ArmorHeader :=
  match s.splitOn ":" with
  | title :: r :: rs => do
    let parts := (Lib.trimWhiteSpace (":".intercalate (r :: rs))).splitOn ";"
    let values := ((Lib.trimWhiteSpace (parts.headD "")).splitOn ",").map Lib.trimWhiteSpace
    let params ← parts.tail.mapM fun p => match s.splitOn "=" with
      | n :: v :: vs => .ok (Lib.trimWhiteSpace n, Lib.trimWhiteSpace ("=".intercalate (v :: vs)))
      | _ => .error (.invalidHeaderParam title p)
    return ⟨title, values, params⟩
  | _ => .error (.invalidHeaderFormat s)

/-- The base85 alphabet (RFC 1924). -/
def base85Alphabet : List UInt8 :=
  ("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz" ++
    "!#$%&()*+-;<=>?@^_`{|}~").toUTF8.toList

/-- `base85::decode`: five characters give four bytes (sums wrapping as `u32`); a last group of
two to four gives one to three, missing digits counting 126; one alone, or a byte outside the
alphabet, fails. -/
def base85Decode (s : String) : Option Bytes :=
  let digit (b : UInt8) : Option UInt32 := (base85Alphabet.idxOf? b).map (·.toUInt32)
  let word (ds : List UInt32) : UInt32 := ds.foldl (fun acc d => acc * 85 + d) 0
  let bytes (w : UInt32) : Bytes := [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8,
    w.toUInt8]
  let rec go : List UInt8 → Option Bytes
    | a :: b :: c :: d :: e :: rest => do
      let w := word [← digit a, ← digit b, ← digit c, ← digit d, ← digit e]
      return bytes w ++ (← go rest)
    | [] => some []
    | [_] => none
    | a :: rest => do
      let ds ← (a :: rest).mapM digit
      return (bytes (word (ds ++ List.replicate (5 - ds.length) 126))).take rest.length
  go s.toUTF8.toList

/-- A line of an armor: text, or the base85 lines of some data. -/
inductive ArmorLine where
  | text (s : String)
  | data (d : StrictData)
  deriving DecidableEq, Repr

/-- The text of a line; base85 has no `:`. -/
def ArmorLine.str : ArmorLine → String
  | .text s => s
  | .data d => "b85" ++ d.checksum

/-- `display_ascii_armored`: plate, headers, checksum, an empty line, the data, an empty line,
plate. -/
def armor (title : String) (headers : List ArmorHeader) (d : StrictData) : List ArmorLine :=
  [.text s!"-----BEGIN {title}-----"] ++
    headers.flatMap (fun h => ((toString h).splitOn "\n").map .text) ++
    [.text s!"Check-SHA256: {d.checksum}", .text "", .data d, .text "",
      .text s!"-----END {title}-----"]

def isHexText (s : String) : Bool :=
  s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- `from_ascii_armored_str` up to the data: from the line after the BEGIN plate, headers to an
empty line (the checksum header one value, no parameters), data to the END plate, then the
checksum. Data lines among text read as bytes that decode as no container. -/
def unarmor (title : String) (ls : List ArmorLine) :
    Except ArmorParseError (List ArmorHeader × StrictData) := do
  let rest := (ls.dropWhile (·.str != s!"-----BEGIN {title}-----")).drop 1
  let mut checksum : Option String := none
  let mut headers : List ArmorHeader := []
  for l in rest.takeWhile (·.str != "") do
    let h ← ArmorHeader.parse l.str
    if h.title == "Check-SHA256" then
      if !h.params.isEmpty then throw .nonEmptyChecksumParams
      let [v] := h.values | throw .multipleChecksums
      checksum := some v
    else headers := headers ++ [h]
  let block := ((rest.dropWhile (·.str != "")).drop 1).takeWhile
    (·.str != s!"-----END {title}-----")
  let texts := String.join (block.filterMap fun | .text s => some s | .data _ => none)
  let datas := block.filterMap fun | .data d => some d | .text _ => none
  -- data of no bytes is no text
  if datas.all (· == .other []) && (Lib.trimWhiteSpace texts).isEmpty then throw .wrongStructure
  let d ← match datas, texts with
    | [d], "" => pure d
    | [], t => match base85Decode t with
      | some b => pure (.other b)
      | none => throw .base85
    | _, t => if (base85Decode t).isSome || t.isEmpty then pure (.other []) else throw .base85
  if let some c := checksum then
    if c.length != 64 || !isHexText c then throw .unparsableChecksum
    if c.toLower != d.checksum then throw .mismatchedChecksum
  return (headers, d)

/-- An id text: the prefix and eight hex digits. -/
def isIdText (pfx v : String) : Bool :=
  let digits := (v.drop pfx.length).toString
  v.startsWith pfx && digits.length == 8 && isHexText digits

/-- `with_headers_data`: the `Id` header, one value, an id; the data decoded; the ids equal. -/
def withHeadersData {α : Type} (headers : List ArmorHeader) (idPrefix : String)
    (decode : StrictData → Option α) (idOf : α → String) (d : StrictData) :
    Except StrictArmorError α := do
  let some h := headers.find? (·.title == "Id") | throw .missedId
  let [v] := h.values | throw .multipleIds
  if !isIdText idPrefix v then throw (.invalidId v)
  let some a := decode d | throw .deserialize
  if idOf a != v then throw (.mismatchedId (idOf a) v)
  return a

/-! ## Consignments and schema definitions as files and armor -/

namespace ContainerFile

def of (k : FileKind) (d : StrictData) (status : Option Status := none) : ContainerFile :=
  ⟨rgbFilePrefix ++ Bytes.ofString k.magic, d, status⟩

/-- The prefix and the magic bytes a loader reads: the file's first seven bytes, the data's own
completing a shorter head. Data other than raw bytes begins with neither; a file shorter than
seven bytes does not decode. -/
def prefixMagic (f : ContainerFile) : Except LoadError (Option (Bytes × Bytes)) :=
  let lead := match f.data with
    | .other b => some (f.head ++ b)
    | _ => if f.head.length ≥ 7 then some f.head else none
  match lead with
  | some bs => if bs.length < 7 then .error .decode else .ok (some (bs.take 4, (bs.drop 4).take 3))
  | none => .ok none

/-- The data, misaligned when more bytes precede it. -/
def body (f : ContainerFile) : Except LoadError StrictData :=
  if f.head.length > 7 then .error .decode else .ok f.data

/-- Prefix and magic of `k`, then the data. -/
def read (f : ContainerFile) (k : FileKind) : Except LoadError StrictData := do
  let some (p, m) ← f.prefixMagic | throw .invalidMagic
  if p != rgbFilePrefix || m != Bytes.ofString k.magic then throw .invalidMagic
  f.body

/-- `SchemaDefinition::load`. -/
def loadSchemaDefinition (f : ContainerFile) : Except LoadError SchemaDefinition := do
  let .schemaDef d ← f.read .schemaDef | throw .decode
  return d

/-- `Contract::load` and `Transfer::load`: a consignment decodes whatever its transfer flag; a V0
one does not. -/
def loadConsignment (f : ContainerFile) (transfer : Bool) : Except LoadError Consignment := do
  let .consignment c ← f.read (if transfer then .transfer else .contract) | throw .decode
  return c

/-- A V0 consignment under the same magic bytes. -/
def loadConsignmentV0 (f : ContainerFile) (transfer : Bool) : Except LoadError ConsignmentV0 := do
  let .consignmentV0 c ← f.read (if transfer then .transfer else .contract) | throw .decode
  return c

/-- `strict_deserialize_from_file`'s text for bytes after the data. -/
def notEntirelyConsumed : String :=
  "data are not entirely consumed during strict deserialize operation"

/-- Model text of strict decoding failing: the bytes are not of the type read. -/
def undecodable : String := "data do not decode as the type read"

/-- `strict_deserialize_from_file`: a file of the data alone, without the container's head. -/
def deserialize (f : ContainerFile) : Except String StrictData :=
  if !f.head.isEmpty then .error undecodable
  else if f.status.isSome then .error notEntirelyConsumed
  else .ok f.data

/-- `ValidConsignment::load_file`: the consignment, then its JSON status. -/
def loadValid (f : ContainerFile) (transfer : Bool) : Except LoadError ValidConsignment := do
  let .consignment c ← f.read (if transfer then .validTransfer else .validContract)
    | throw .decode
  let some st := f.status | throw .json
  return ⟨c, st⟩

end ContainerFile

def SchemaDefinition.save (d : SchemaDefinition) : ContainerFile := .of .schemaDef (.schemaDef d)

/-- `Contract::save` or `Transfer::save`. -/
def Consignment.save (c : Consignment) (transfer : Bool) : ContainerFile :=
  .of (if transfer then .transfer else .contract) (.consignment c)

/-- `ValidConsignment::save_file`: the consignment and its status. -/
def ValidConsignment.save (v : ValidConsignment) (transfer : Bool) : ContainerFile :=
  .of (if transfer then .validTransfer else .validContract) (.consignment v.consignment)
    (some v.status)

/-- A file of any of the three containers (`UniversalFile`). -/
inductive UniversalFile where
  | schemaDef (d : SchemaDefinition)
  | contract (c : Consignment)
  | transfer (c : Consignment)
  deriving DecidableEq, Repr

/-- `UniversalFile::load`: the prefix, then the container its magic names. -/
def UniversalFile.load (f : ContainerFile) : Except LoadError UniversalFile := do
  let some (p, m) ← f.prefixMagic | throw .invalidMagic
  if p != rgbFilePrefix then throw .invalidMagic
  let k ← if m == Bytes.ofString "SD2" then pure FileKind.schemaDef
    else if m == Bytes.ofString "CON" then pure .contract
    else if m == Bytes.ofString "TFR" then pure .transfer
    else throw .invalidMagic
  match k, ← f.body with
  | .schemaDef, .schemaDef d => return .schemaDef d
  | .contract, .consignment c => return .contract c
  | .transfer, .consignment c => return .transfer c
  | _, _ => throw .decode

namespace Consignment

/-- The armor id: `rgb:csg:` and the consignment id. -/
def armorId (c : Consignment) : String := s!"rgb:csg:{c.consignmentId}"

/-- `armor_headers` after the id: version, type, contract and schema. -/
def armorHeaders (c : Consignment) : List ArmorHeader :=
  [ ⟨"Id", [c.armorId], []⟩, ⟨"Version", ["1"], []⟩
  , ⟨"Type", [if c.transfer then "transfer" else "contract"], []⟩
  , ⟨"Contract", [toString c.contractId], []⟩, ⟨"Schema", [toString c.schemaId], []⟩ ]

def toArmored (c : Consignment) : List ArmorLine :=
  armor "RGB CONSIGNMENT" c.armorHeaders (.consignment c)

/-- `from_ascii_armored_str` (`Contract::load_armored`): no type check. -/
def ofArmored (ls : List ArmorLine) : Except StrictArmorError Consignment := do
  let (hs, d) ← (unarmor "RGB CONSIGNMENT" ls).mapError .armor
  withHeadersData hs "rgb:csg:" (fun | .consignment c => some c | _ => none) (·.armorId) d

/-- `Consignment::from_str`: the armor, then the consignment type. -/
def parseArmored (ls : List ArmorLine) (transfer : Bool) :
    Except ConsignmentParseError Consignment := do
  let c ← (ofArmored ls).mapError .armor
  if c.transfer != transfer then throw .type
  return c

end Consignment

namespace SchemaDefinition

/-- The headers: id, name, the type libraries' names, the scripts' ids. -/
def armorHeaders (d : SchemaDefinition) : List ArmorHeader :=
  [⟨"Id", [toString d.schemaId], []⟩, ⟨"Name", [d.schema.name], []⟩] ++
    d.libs.values.map (fun l => ⟨"Type-Lib", [l.name], []⟩) ++
    d.scripts.keys.map (fun k => ⟨"Alu-Lib", [k], []⟩)

def toArmored (d : SchemaDefinition) : List ArmorLine :=
  armor "RGB SCHEMA DEFINITION" d.armorHeaders (.schemaDef d)

/-- `SchemaDefinition::from_str`. -/
def ofArmored (ls : List ArmorLine) : Except StrictArmorError SchemaDefinition := do
  let (hs, d) ← (unarmor "RGB SCHEMA DEFINITION" ls).mapError .armor
  withHeadersData hs "rgb:sch:" (fun | .schemaDef s => some s | _ => none)
    (toString ·.schemaId) d

end SchemaDefinition

/-! ## Schema definitions in the stash -/

namespace Stock

/-- `import_schema_definition`: verified, then stored with its type libraries, which join those
of earlier imports of the schema. -/
def importSchemaDefinition (s : Stock) (d : SchemaDefinition) : Except StockError Stock := do
  let r ← d.verify.mapError (.schemaDef d.schemaId)
  let s := s.importSchema r
  let old := ((s.typeLibs.find? (·.1 == d.schemaId)).map (·.2)).getD []
  let libs := old ++ d.libs.values.filter fun l => !old.any (·.id == l.id)
  return { s with typeLibs := s.typeLibs.filter (·.1 != d.schemaId) ++ [(d.schemaId, libs)] }

/-- `export_schema_definition`: the schema, the type libraries of its imports, and its
scripts. A schema stored as rules alone (`importSchema`) has no type libraries. -/
def exportSchemaDefinition (s : Stock) (id : SchemaId) : Except StockError SchemaDefinition := do
  let some r := s.rules? id | throw (.schemaNotImported id)
  return .of r.schema (((s.typeLibs.find? (·.1 == id)).map (·.2)).getD []) r.scripts

end Stock

end Rgb
