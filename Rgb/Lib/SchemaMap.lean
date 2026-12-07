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

/-- The contract id the model reads from an asset id's text: it cannot read a digest back from
that text, so the id holds the text. -/
def assetIdContract (assetId : String) : ContractId := ⟨Digest.of "asset-id" [assetId]⟩

/-- `ContractId::from_str` of an asset id: the id of the contract among `known` with that text,
else a contract id holding the text. -/
def contractIdOfAssetId (known : List ContractId) (assetId : String) : ContractId :=
  (known.find? (toString · == assetId)).getD (assetIdContract assetId)

/-- A linked contract as the wallet commits it: the contract id of the asset id, among the
contracts `known` to the wallet. -/
def linkedContractValue (assetId : String) (known : List ContractId := []) : StrictValue :=
  .contractId (contractIdOfAssetId known assetId).d

/-- The asset id of a linked contract value: the text it holds, or a contract id's text. -/
def linkedContractText (d : Digest) : String :=
  if d.tag == "asset-id" then d.data else toString (ContractId.mk d)

end Rgb.Lib
