import Rgb.Ops.ContractData
import Rgb.Schemas.Standard

/-!
# Schema wrappers

The readers rgb-schemas gives over a contract's data, one wrapper per standard schema. A
wrapper is made for a contract of its schema only, and a reader of a value the schema requires
takes its first (latest) value; where rgb-schemas panics (another schema, a missing value, a
burn type without a burned global) a reader fails with the panic's message
(`ContractError.panic`), as it does where the contract data readers panic.
-/

namespace Rgb.Schemas

open Rgb

/-- A value as its type (`from_strict_val_unchecked`); `global_raw` has checked the type. -/
def decode {α : Type} (f : StrictValue → Option α) (v : StrictValue) : Except ContractError α :=
  match f v with
  | some a => pure a
  | none => throw (.panic "unvalidated contract data in store")

/-- The first (latest) value of a global the schema requires; rgb-schemas panics on none. -/
def required {α : Type} (tag : String) (d : ContractData) (name : String)
    (f : StrictValue → Option α) (count : String := "at least one item") :
    Except ContractError α := do
  let some v := (← d.global name).head?
    | throw (.panic s!"{tag} requires global state `{name}` to have {count}")
  decode f v

/-- The first (latest) value of an optional global. -/
def optional {α : Type} (d : ContractData) (name : String) (f : StrictValue → Option α) :
    Except ContractError (Option α) := do
  match (← d.global name).head? with
  | some v => some <$> decode f v
  | none => pure none

/-- The amounts of a global by name, latest first. -/
def amounts (d : ContractData) (name : String) : Except ContractError (List UInt64) := do
  (← d.global name).mapM (decode StrictValue.asAmount?)

/-- A total of amounts, saturating (`Sum for Amount`). -/
def sum (xs : List UInt64) : UInt64 := amountSum xs

/-- A link global: none, the one contract, or `MultipleValues` (`extract_single_contract_id`). -/
def singleContractId (d : ContractData) (name : String) :
    Except ContractError (Except LinkError (Option ContractId)) := do
  match ← d.global name with
  | [] => pure (.ok none)
  | [v] => (fun c => .ok (some ⟨c⟩)) <$> decode (fun | .contractId c => some c | _ => none) v
  | _ => pure (.error .multipleValues)

def assetSpec? : StrictValue → Option AssetSpec | .assetSpec s => some s | _ => none
def terms? : StrictValue → Option ContractTerms | .contractTerms t => some t | _ => none
def name? : StrictValue → Option Name | .name n => some n | _ => none
def details? : StrictValue → Option Details | .details d => some d | _ => none
def precision? : StrictValue → Option Precision | .precision p => some p | _ => none
def burnReason? : StrictValue → Option BurnReason | .burnReason r => some r | _ => none

/-- A wrapper of a contract of `schema` (`SchemaWrapper::with`); rgb-schemas panics on another
schema. -/
def wrap (schema : Schema) (tag : String) (d : ContractData) : Except ContractError ContractData :=
  if d.schema.schemaId == schema.schemaId then pure d
  else throw (.panic s!"the provided schema is not {tag}")

/-- NIA (`NiaWrapper`). -/
structure NiaWrapper where
  data : ContractData
  deriving Inhabited

namespace NiaWrapper
def make (d : ContractData) : Except ContractError NiaWrapper := mk <$> wrap nia "NIA" d
def spec (w : NiaWrapper) := required "NIA" w.data "spec" assetSpec?
def contractTerms (w : NiaWrapper) := required "NIA" w.data "terms" terms?
def totalIssuedSupply (w : NiaWrapper) := sum <$> amounts w.data "issuedSupply"
def allocations (w : NiaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
end NiaWrapper

/-- CFA (`CfaWrapper`). -/
structure CfaWrapper where
  data : ContractData
  deriving Inhabited

namespace CfaWrapper
def make (d : ContractData) : Except ContractError CfaWrapper := mk <$> wrap cfa "CFA" d
def name (w : CfaWrapper) := required "CFA" w.data "name" name?
def details (w : CfaWrapper) := optional w.data "details" details?
def precision (w : CfaWrapper) := required "CFA" w.data "precision" precision?
def totalIssuedSupply (w : CfaWrapper) := sum <$> amounts w.data "issuedSupply"
def contractTerms (w : CfaWrapper) := required "CFA" w.data "terms" terms?
def allocations (w : CfaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
end CfaWrapper

/-- UDA (`UdaWrapper`). -/
structure UdaWrapper where
  data : ContractData
  deriving Inhabited

namespace UdaWrapper
def make (d : ContractData) : Except ContractError UdaWrapper := mk <$> wrap uda "UDA" d
def spec (w : UdaWrapper) := required "UDA" w.data "spec" assetSpec?
def contractTerms (w : UdaWrapper) := required "UDA" w.data "terms" terms?
def tokenData (w : UdaWrapper) :=
  required "UDA" w.data "tokens" fun | .tokenData t => some t | _ => none
def allocations (w : UdaWrapper) (f : AssignmentsFilter) := w.data.dataRaw osAsset f
end UdaWrapper

/-- IFA (`IfaWrapper`). -/
structure IfaWrapper where
  data : ContractData
  deriving Inhabited

namespace IfaWrapper
def make (d : ContractData) : Except ContractError IfaWrapper := mk <$> wrap ifa "IFA" d
def spec (w : IfaWrapper) := required "IFA" w.data "spec" assetSpec?
def contractTerms (w : IfaWrapper) := required "IFA" w.data "terms" terms?
def rejectListUrl (w : IfaWrapper) :=
  optional w.data "rejectListUrl" fun | .rejectListUrl u => some u | _ => none
def issuanceAmounts (w : IfaWrapper) := amounts w.data "issuedSupply"
def totalIssuedSupply (w : IfaWrapper) := sum <$> w.issuanceAmounts
/-- The global a burn of the type records (`burn_global_by_assignment`). -/
def burnGlobal (t : AssignmentType) : Except ContractError String :=
  if t == osAsset then pure "burnedAsset" else if t == osInflation then pure "burnedInflation"
  else throw (.panic s!"unexpected assignment type {t}")
/-- Amounts burned by each burn of the type, latest first (`burn_amounts`). -/
def burnAmounts (w : IfaWrapper) (t : AssignmentType) : Except ContractError (List UInt64) := do
  amounts w.data (← burnGlobal t)
def totalBurned (w : IfaWrapper) (t : AssignmentType) := sum <$> w.burnAmounts t
def burnReasons (w : IfaWrapper) : Except ContractError (List BurnReason) := do
  (← w.data.global "burnReason").mapM (decode burnReason?)
def maxSupply (w : IfaWrapper) := sum <$> amounts w.data "maxSupply"
def allocations (w : IfaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
def inflationAllocations (w : IfaWrapper) (f : AssignmentsFilter) :=
  w.data.fungibleRaw osInflation f
def linkTo (w : IfaWrapper) := singleContractId w.data "linkedToContract"
def linkFrom (w : IfaWrapper) := singleContractId w.data "linkedFromContract"
end IfaWrapper

/-- BFA (`BfaWrapper`). -/
structure BfaWrapper where
  data : ContractData
  deriving Inhabited

namespace BfaWrapper
def make (d : ContractData) : Except ContractError BfaWrapper := mk <$> wrap bfa "BFA" d
def ticker (w : BfaWrapper) :=
  required "BFA" w.data "ticker" fun | .unicodeTicker t => some t | _ => none
def name (w : BfaWrapper) := required "BFA" w.data "name" name?
def details (w : BfaWrapper) := optional w.data "details" details?
def precision (w : BfaWrapper) := required "BFA" w.data "precision" precision?
def contractTerms (w : BfaWrapper) := required "BFA" w.data "terms" terms?
def rejectList (w : BfaWrapper) :=
  optional w.data "rejectList" fun | .rejectListLocation l => some l | _ => none
def totalIssuedSupply (w : BfaWrapper) := sum <$> amounts w.data "issuedSupply"
def burnAmounts (w : BfaWrapper) := amounts w.data "burnedAsset"
def totalBurned (w : BfaWrapper) := sum <$> w.burnAmounts
def burnReasons (w : BfaWrapper) : Except ContractError (List BurnReason) := do
  (← w.data.global "burnReason").mapM (decode burnReason?)
def allocations (w : BfaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
def mintRights (w : BfaWrapper) (f : AssignmentsFilter) := w.data.rights "mintRight" f
def bridgeLocation (w : BfaWrapper) :=
  required "BFA" w.data "bridgeLocation" (fun | .bridgeLocation l => some l | _ => none)
    "one item"
def linkTo (w : BfaWrapper) := singleContractId w.data "linkedToContract"
def linkFrom (w : BfaWrapper) := singleContractId w.data "linkedFromContract"
end BfaWrapper

/-- PFA (`PfaWrapper`). -/
structure PfaWrapper where
  data : ContractData
  deriving Inhabited

namespace PfaWrapper
def make (d : ContractData) : Except ContractError PfaWrapper := mk <$> wrap pfa "PFA" d
def spec (w : PfaWrapper) := required "PFA" w.data "spec" assetSpec?
def contractTerms (w : PfaWrapper) := required "PFA" w.data "terms" terms?
def totalIssuedSupply (w : PfaWrapper) := sum <$> amounts w.data "issuedSupply"
def allocations (w : PfaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
end PfaWrapper

end Rgb.Schemas
