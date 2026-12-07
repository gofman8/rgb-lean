import Rgb.Ops.ContractData
import Rgb.Schemas.Standard

/-!
# Schema wrappers

The readers rgb-schemas gives over a contract's data, one wrapper per standard schema. A
wrapper is made for a contract of its schema only, and a reader of a value the schema requires
takes its first (latest) value; where rgb-schemas panics (another schema, a missing value, a
burn type without a burned global) the model answers none.
-/

namespace Rgb.Schemas

open Rgb

/-- The first (latest) value of a global by name. -/
def firstValue (d : ContractData) (name : String) : Option StrictValue :=
  (d.global name).bind (·.head?)

/-- The amounts of a global by name, latest first. -/
def amounts (d : ContractData) (name : String) : List UInt64 :=
  ((d.global name).getD []).filterMap StrictValue.asAmount?

def sum (xs : List UInt64) : UInt64 := xs.foldl (· + ·) 0

/-- A link global: none, the one contract, or `MultipleValues` (`extract_single_contract_id`). -/
def singleContractId (d : ContractData) (name : String) : Except LinkError (Option ContractId) :=
  match (d.global name).getD [] with
  | [] => .ok none
  | [.contractId c] => .ok (some ⟨c⟩)
  | [_] => .ok none
  | _ => .error .multipleValues

def assetSpec? : Option StrictValue → Option AssetSpec | some (.assetSpec s) => some s | _ => none
def terms? : Option StrictValue → Option ContractTerms
  | some (.contractTerms t) => some t
  | _ => none

/-- A wrapper of a contract of `schema` (`SchemaWrapper::with`). -/
def wrap (schema : Schema) (d : ContractData) : Option ContractData :=
  if d.schema.schemaId == schema.schemaId then some d else none

/-- NIA (`NiaWrapper`). -/
structure NiaWrapper where
  data : ContractData
  deriving Inhabited

namespace NiaWrapper
def make? (d : ContractData) : Option NiaWrapper := (wrap nia d).map (⟨·⟩)
def spec (w : NiaWrapper) : Option AssetSpec := assetSpec? (firstValue w.data "spec")
def contractTerms (w : NiaWrapper) : Option ContractTerms := terms? (firstValue w.data "terms")
def totalIssuedSupply (w : NiaWrapper) : UInt64 := sum (amounts w.data "issuedSupply")
def allocations (w : NiaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
end NiaWrapper

/-- CFA (`CfaWrapper`). -/
structure CfaWrapper where
  data : ContractData
  deriving Inhabited

namespace CfaWrapper
def make? (d : ContractData) : Option CfaWrapper := (wrap cfa d).map (⟨·⟩)
def name (w : CfaWrapper) : Option Name :=
  match firstValue w.data "name" with | some (.name n) => some n | _ => none
def details (w : CfaWrapper) : Option Details :=
  match firstValue w.data "details" with | some (.details d) => some d | _ => none
def precision (w : CfaWrapper) : Option Precision :=
  match firstValue w.data "precision" with | some (.precision p) => some p | _ => none
def totalIssuedSupply (w : CfaWrapper) : UInt64 := sum (amounts w.data "issuedSupply")
def contractTerms (w : CfaWrapper) : Option ContractTerms := terms? (firstValue w.data "terms")
def allocations (w : CfaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
end CfaWrapper

/-- UDA (`UdaWrapper`). -/
structure UdaWrapper where
  data : ContractData
  deriving Inhabited

namespace UdaWrapper
def make? (d : ContractData) : Option UdaWrapper := (wrap uda d).map (⟨·⟩)
def spec (w : UdaWrapper) : Option AssetSpec := assetSpec? (firstValue w.data "spec")
def contractTerms (w : UdaWrapper) : Option ContractTerms := terms? (firstValue w.data "terms")
def tokenData (w : UdaWrapper) : Option TokenData :=
  match firstValue w.data "tokens" with | some (.tokenData t) => some t | _ => none
def allocations (w : UdaWrapper) (f : AssignmentsFilter) := w.data.dataRaw osAsset f
end UdaWrapper

/-- IFA (`IfaWrapper`). -/
structure IfaWrapper where
  data : ContractData
  deriving Inhabited

namespace IfaWrapper
def make? (d : ContractData) : Option IfaWrapper := (wrap ifa d).map (⟨·⟩)
def spec (w : IfaWrapper) : Option AssetSpec := assetSpec? (firstValue w.data "spec")
def contractTerms (w : IfaWrapper) : Option ContractTerms := terms? (firstValue w.data "terms")
def rejectListUrl (w : IfaWrapper) : Option RejectListUrl :=
  match firstValue w.data "rejectListUrl" with | some (.rejectListUrl u) => some u | _ => none
def issuanceAmounts (w : IfaWrapper) : List UInt64 := amounts w.data "issuedSupply"
def totalIssuedSupply (w : IfaWrapper) : UInt64 := sum w.issuanceAmounts
/-- The global a burn of the type records (`burn_global_by_assignment`). -/
def burnGlobal? (t : AssignmentType) : Option String :=
  if t == osAsset then some "burnedAsset" else if t == osInflation then some "burnedInflation"
  else none
/-- Amounts burned by each burn of the type, latest first (`burn_amounts`). -/
def burnAmounts (w : IfaWrapper) (t : AssignmentType) : Option (List UInt64) :=
  (burnGlobal? t).map (amounts w.data)
def totalBurned (w : IfaWrapper) (t : AssignmentType) : Option UInt64 := (w.burnAmounts t).map sum
def burnReasons (w : IfaWrapper) : List BurnReason :=
  ((w.data.global "burnReason").getD []).filterMap fun | .burnReason r => some r | _ => none
def maxSupply (w : IfaWrapper) : UInt64 := sum (amounts w.data "maxSupply")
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
def make? (d : ContractData) : Option BfaWrapper := (wrap bfa d).map (⟨·⟩)
def ticker (w : BfaWrapper) : Option UnicodeTicker :=
  match firstValue w.data "ticker" with | some (.unicodeTicker t) => some t | _ => none
def name (w : BfaWrapper) : Option Name :=
  match firstValue w.data "name" with | some (.name n) => some n | _ => none
def details (w : BfaWrapper) : Option Details :=
  match firstValue w.data "details" with | some (.details d) => some d | _ => none
def precision (w : BfaWrapper) : Option Precision :=
  match firstValue w.data "precision" with | some (.precision p) => some p | _ => none
def contractTerms (w : BfaWrapper) : Option ContractTerms := terms? (firstValue w.data "terms")
def rejectList (w : BfaWrapper) : Option RejectListLocation :=
  match firstValue w.data "rejectList" with | some (.rejectListLocation l) => some l | _ => none
def totalIssuedSupply (w : BfaWrapper) : UInt64 := sum (amounts w.data "issuedSupply")
def burnAmounts (w : BfaWrapper) : List UInt64 := amounts w.data "burnedAsset"
def totalBurned (w : BfaWrapper) : UInt64 := sum w.burnAmounts
def burnReasons (w : BfaWrapper) : List BurnReason :=
  ((w.data.global "burnReason").getD []).filterMap fun | .burnReason r => some r | _ => none
def allocations (w : BfaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
def mintRights (w : BfaWrapper) (f : AssignmentsFilter) := w.data.rights "mintRight" f
def bridgeLocation (w : BfaWrapper) : Option BridgeLocation :=
  match firstValue w.data "bridgeLocation" with | some (.bridgeLocation l) => some l | _ => none
def linkTo (w : BfaWrapper) := singleContractId w.data "linkedToContract"
def linkFrom (w : BfaWrapper) := singleContractId w.data "linkedFromContract"
end BfaWrapper

/-- PFA (`PfaWrapper`). -/
structure PfaWrapper where
  data : ContractData
  deriving Inhabited

namespace PfaWrapper
def make? (d : ContractData) : Option PfaWrapper := (wrap pfa d).map (⟨·⟩)
def spec (w : PfaWrapper) : Option AssetSpec := assetSpec? (firstValue w.data "spec")
def contractTerms (w : PfaWrapper) : Option ContractTerms := terms? (firstValue w.data "terms")
def totalIssuedSupply (w : PfaWrapper) : UInt64 := sum (amounts w.data "issuedSupply")
def allocations (w : PfaWrapper) (f : AssignmentsFilter) := w.data.fungibleRaw osAsset f
end PfaWrapper

end Rgb.Schemas
