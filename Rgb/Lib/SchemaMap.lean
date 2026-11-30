import Rgb.Lib.Enums
import Rgb.Schemas.Standard

/-!
# rgb-lib's schemas

The standard schema behind each asset schema rgb-lib supports, and the asset schema of a
schema id (`AssetSchema::try_from(SchemaId)`). PFA is in `rgb-schemas` only, so no asset
schema has its id.
-/

namespace Rgb.Lib

namespace AssetSchema

/-- Standard schema rules: the schema and its script libraries. -/
def rules : AssetSchema → SchemaRules
  | .nia => Schemas.niaRules | .uda => Schemas.udaRules | .cfa => Schemas.cfaRules
  | .ifa => Schemas.ifaRules | .bfa => Schemas.bfaRules

/-- The standard schema. -/
def schema (s : AssetSchema) : Schema := s.rules.schema

/-- The asset schema of a schema id, if rgb-lib supports it. -/
def ofSchemaId? (id : SchemaId) : Option AssetSchema := all.find? (·.schema.schemaId == id)

end AssetSchema

/-- A linked contract as the wallet commits it: the model cannot read a digest back from an
asset id's text, so the value holds that text in place of the contract id. -/
def linkedContractValue (assetId : String) : StrictValue :=
  .contractId (Digest.of "asset-id" [assetId])

/-- The asset id of a linked contract value: the text it holds, or a contract id's text. -/
def linkedContractText (d : Digest) : String :=
  if d.tag == "asset-id" then d.data else toString (ContractId.mk d)

end Rgb.Lib
