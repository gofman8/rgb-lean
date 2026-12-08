import Rgb.Ops.Container
import Rgb.Examples.Validation

/-!
# Container scenarios: files, ASCII armor, schema definitions, V0 consignments
-/

namespace Rgb.Examples.ContainerScenario

open Rgb Rgb.Schemas Rgb.Examples.NiaValidation

/-! ## Schema definitions -/

def std : TypeLib := { name := "Std", defines := [.other "U8"] }
def rgbContract : TypeLib :=
  { name := "RGBContract", defines := [.assetSpec, .contractTerms, .amount, .details]
    dependencies := [std.id] }
def bitcoin : TypeLib := { name := "Bitcoin", defines := [.bytes32] }
def niaDef : SchemaDefinition := .of nia [rgbContract, std] [niaLib]

-- the NIA definition verifies to the NIA rules
#guard niaDef.verify == .ok niaRules
-- in order: libraries under their own ids, dependencies, the schema's types, unused libraries,
-- scripts under their own ids, then the rules
def misKeyed : SchemaDefinition :=
  { niaDef with libs := niaDef.libs.insert "stl:other" rgbContract }
#guard misKeyed.verify == .error (.typeLibIdMismatch "stl:other" rgbContract.id)
#guard (SchemaDefinition.of nia [rgbContract] [niaLib]).verify == .error (.incompleteTypeLibs
  s!"required dependency `{std.id}` was not imported into the builder.")
#guard (SchemaDefinition.of nia [{ rgbContract with defines := [.assetSpec, .amount] }, std]
  [niaLib]).verify == .error (.typeAbsent .contractTerms)
-- an absent dependency goes before an absent type and an unused library
#guard (SchemaDefinition.of nia [{ rgbContract with defines := [.assetSpec, .amount] }, bitcoin]
  [niaLib]).verify == .error (.incompleteTypeLibs
    s!"required dependency `{std.id}` was not imported into the builder.")
#guard (SchemaDefinition.of nia [rgbContract, std, bitcoin] [niaLib]).verify
  == .error (.typeLibExtraneous bitcoin.id)
#guard ({ niaDef with scripts := OrdMap.ofList [("alu:other", niaLib)] } : SchemaDefinition).verify
  == .error (.scriptIdMismatch "alu:other" niaLib.id)
#guard (SchemaDefinition.of nia [rgbContract, std] []).verify == .error (.scriptAbsent niaLib.id)
def badSchema : Schema :=
  { nia with genesis := { nia.genesis with metadata := OrdSet.ofList [⟨9⟩] } }
#guard (SchemaDefinition.of badSchema [rgbContract, std] [niaLib]).verify
  == .error (.schema (.schemaOpMetaTypeUnknown .genesis ⟨9⟩))
-- a stash imports a definition once and exports what it imported; a later import of the schema
-- adds its other libraries
def imported : Stock := (({} : Stock).importSchemaDefinition niaDef).toOption.get!
#guard imported.rules? nia.schemaId == some niaRules
#guard ((imported.importSchemaDefinition niaDef).map fun s => (s.schemas.length, s.typeLibs.length))
  == .ok (1, 1)
#guard imported.exportSchemaDefinition nia.schemaId == .ok niaDef
def wider : TypeLib := { rgbContract with defines := rgbContract.defines ++ [.ticker] }
#guard ((imported.importSchemaDefinition (.of nia [wider, std] [niaLib])).bind
  (·.exportSchemaDefinition nia.schemaId)).map (·.libs.keys)
  == .ok (OrdSet.ofList [rgbContract.id, std.id, wider.id]).toList
#guard ({} : Stock).exportSchemaDefinition nia.schemaId == .error (.schemaNotImported nia.schemaId)
#guard (({} : Stock).importSchemaDefinition (.of nia [rgbContract] [niaLib])).map (fun _ => ())
  matches .error (.schemaDef _ (.incompleteTypeLibs _))
-- a schema stored as rules alone exports without type libraries
#guard ((Stock.importSchema {} niaRules).exportSchemaDefinition nia.schemaId).map (·.libs.size)
  == .ok 0

/-! ## Files -/

def contract : Consignment := contractOf genesis
def transfer : Consignment := transferOf [wb1]
-- each container under its magic bytes, read back
#guard (contract.save false).loadConsignment false == .ok contract
#guard (transfer.save true).loadConsignment true == .ok transfer
#guard niaDef.save.loadSchemaDefinition == .ok niaDef
#guard UniversalFile.load (contract.save false) == .ok (.contract contract)
#guard UniversalFile.load (transfer.save true) == .ok (.transfer transfer)
#guard UniversalFile.load niaDef.save == .ok (.schemaDef niaDef)
/-- `f` with other bytes before its data. -/
def withHead (f : ContainerFile) (h : Bytes) : ContainerFile := { f with head := h }
-- another container's magic, a magic no container has, another prefix; the data's first bytes
-- complete a shorter head, and a file of fewer than seven bytes does not decode
#guard (contract.save false).loadConsignment true == .error .invalidMagic
#guard (withHead niaDef.save (rgbFilePrefix ++ Bytes.ofString "SDF")).loadSchemaDefinition
  == .error .invalidMagic
#guard (withHead (contract.save false) (Bytes.ofString "RGB\x01CON")).loadConsignment false
  == .error .invalidMagic
#guard (withHead (contract.save false) (Bytes.ofString "RGB\x00C")).loadConsignment false
  == .error .invalidMagic
#guard UniversalFile.load (withHead niaDef.save rgbFilePrefix) == .error .invalidMagic
#guard ContainerFile.loadConsignment { head := Bytes.ofString "RGB\x00C", data := .other [0x4F] }
  false == .error .decode
#guard ContainerFile.loadConsignment
  { head := rgbFilePrefix, data := .other (Bytes.ofString "TFR!") } false == .error .invalidMagic
#guard ContainerFile.loadConsignment
  { head := rgbFilePrefix, data := .other (Bytes.ofString "CON!") } false == .error .decode
-- data that is not the container, or misaligned by a byte
#guard (ContainerFile.of .contract (.schemaDef niaDef)).loadConsignment false == .error .decode
#guard (withHead (contract.save false) ((contract.save false).head ++ [0])).loadConsignment false
  == .error .decode
-- a contract file decodes a transfer consignment: the type is not checked
#guard (transfer.save false).loadConsignment false == .ok transfer
-- a validated consignment, with its status; without it, or under another magic
def validContract : ValidConsignment :=
  (contract.validate false niaRules .dumb cfg).toOption.get!
#guard (validContract.save false).loadValid false == .ok validContract
#guard ({ validContract.save false with status := none } : ContainerFile).loadValid false
  == .error .json
#guard (validContract.save false).loadConsignment false == .error .invalidMagic
#guard UniversalFile.load (validContract.save false) == .error .invalidMagic

/-! ## ASCII armor -/

-- a consignment and a schema definition read back from their armor
#guard Consignment.parseArmored contract.toArmored false == .ok contract
#guard Consignment.parseArmored transfer.toArmored true == .ok transfer
#guard SchemaDefinition.ofArmored niaDef.toArmored == .ok niaDef
#guard (niaDef.armorHeaders.map (·.title)) == ["Id", "Name", "Type-Lib", "Type-Lib", "Alu-Lib"]
-- the consignment type is checked by `from_str` only
#guard Consignment.parseArmored contract.toArmored true == .error .type
#guard Consignment.ofArmored contract.toArmored == .ok contract
/-- `contract`'s armor with line `i` replaced. -/
def edited (i : Nat) (l : ArmorLine) : List ArmorLine := contract.toArmored.set i l
def checksumLine : Nat := contract.armorHeaders.length + 1
#guard (contract.toArmored[checksumLine]?.map (·.str)).any (·.startsWith "Check-SHA256: ")
def parse (ls : List ArmorLine) : Except ConsignmentParseError Consignment :=
  Consignment.parseArmored ls false
-- another id, checksum, checksum format
#guard parse (edited 1 (.text "Id: rgb:csg:aaaaaaaa"))
  == .error (.armor (.mismatchedId contract.armorId "rgb:csg:aaaaaaaa"))
#guard parse (edited checksumLine (.text s!"Check-SHA256: {String.ofList (List.replicate 64 'a')}"))
  == .error (.armor (.armor .mismatchedChecksum))
#guard parse (edited checksumLine (.text "Check-SHA256: xyz"))
  == .error (.armor (.armor .unparsableChecksum))
#guard parse (edited checksumLine (.text "Check-SHA256: aa; x=1"))
  == .error (.armor (.armor .nonEmptyChecksumParams))
#guard parse (edited checksumLine (.text "Check-SHA256: aa, bb"))
  == .error (.armor (.armor .multipleChecksums))
-- no empty line before the data: the data reads as a header
def noBreak : List ArmorLine := contract.toArmored.eraseIdx (checksumLine + 1)
#guard parse noBreak == .error (.armor (.armor (.invalidHeaderFormat
  (ArmorLine.data (.consignment contract)).str)))
-- another plate, no id, two ids, a text that is no id
#guard parse (edited 0 (.text "-----BEGIN RGB CONTRACT-----"))
  == .error (.armor (.armor .wrongStructure))
#guard parse (edited 1 (.text "Name: x")) == .error (.armor .missedId)
#guard parse (edited 1 (.text "Id: rgb:csg:aaaaaaaa, rgb:csg:bbbbbbbb"))
  == .error (.armor .multipleIds)
#guard parse (edited 1 (.text "Id: hello")) == .error (.armor (.invalidId "hello"))
-- data of no bytes leaves the block without text
#guard parse (armor "RGB CONSIGNMENT" contract.armorHeaders (.other []))
  == .error (.armor (.armor .wrongStructure))
-- data of another container, under its own checksum
#guard parse (armor "RGB CONSIGNMENT" contract.armorHeaders (.schemaDef niaDef))
  == .error (.armor .deserialize)
-- base85 text: outside the alphabet, or bytes that are no container
def dataLine : Nat := checksumLine + 2
#guard parse (edited dataLine (.text "abc def")) == .error (.armor (.armor .base85))
#guard parse (edited dataLine (.text "0000000000")) == .error (.armor (.armor .mismatchedChecksum))
#guard parse ((edited dataLine (.text "0000000000")).eraseIdx checksumLine)
  == .error (.armor .deserialize)
-- header lines: a parameter splits the whole line at its first `=`
#guard ArmorHeader.parse "Type: contract; a=b"
  == .ok ⟨"Type", ["contract"], [("Type: contract; a", "b")]⟩
#guard ArmorHeader.parse "Type: a, b" == .ok ⟨"Type", ["a", "b"], []⟩
#guard ArmorHeader.parse "nocolon" == .error (.invalidHeaderFormat "nocolon")
#guard ArmorHeader.parse "T: v; noeq" == .error (.invalidHeaderParam "T" " noeq")
-- base85 groups: five characters, four bytes; a last group of two to four; one alone fails
#guard base85Decode "00000" == some [0, 0, 0, 0] && base85Decode "00" == some [0]
#guard base85Decode "0" == none && base85Decode "0000\"" == none
-- a missing digit counts 126, beyond the alphabet
#guard base85Decode "0Q" == some [1]
#guard base85Decode "|NsC0" == some [0xFF, 0xFF, 0xFF, 0xFF]

/-! ## Legacy V0 consignments -/

def v0 (w : PubWitness) : ConsignmentV0 :=
  { transfer := true, genesis, schema := nia, scripts := [niaLib]
    terminals := OrdMap.ofList [(wb1.bundle.bundleId, [bobSeal.conceal])]
    bundles := [{ pubWitness := w, anchor := wb1.anchor, bundle := wb1.bundle }] }
-- with its transaction a V0 transfer converts without a resolver; the rest is dropped
#guard (v0 (.tx wb1.tx)).intoV1 none == .ok transfer
-- a bare txid needs a resolver that knows it
#guard (v0 (.txid wb1.tx.txid)).intoV1 none == .error (.noResolver wb1.tx.txid)
#guard (v0 (.txid wb1.tx.txid)).intoV1 (some resolver) == .ok transfer
#guard (v0 (.txid wb1.tx.txid)).intoV1 (some (chain.resolver .bitcoinRegtest))
  == .error (.unresolved wb1.tx.txid)
def failing : Resolver := { resolver with resolveWitness := fun _ => .error .notSupported }
#guard (v0 (.txid wb1.tx.txid)).intoV1 (some failing) == .error (.resolver .notSupported)
#guard IntoV1Error.text (.resolver .notSupported) == "operation is not supported by this resolver"
-- a V0 stream is no V1 consignment, and the other way round
#guard (ContainerFile.of .transfer (.consignmentV0 (v0 (.tx wb1.tx)))).loadConsignment true
  == .error .decode
#guard (ContainerFile.of .transfer (.consignmentV0 (v0 (.tx wb1.tx)))).loadConsignmentV0 true
  == .ok (v0 (.tx wb1.tx))
#guard (transfer.save true).loadConsignmentV0 true == .error .decode

end Rgb.Examples.ContainerScenario
