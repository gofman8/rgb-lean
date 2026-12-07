import Rgb.Schemas.Wrappers
import Rgb.Examples.Stock
import Rgb.Examples.Schemas

/-!
# Contract data scenarios

The readers of a contract's data over the stashes of the NIA transfer, the history of that
transfer from the receiver's and the issuer's point of view, and the schema wrappers over an
IFA contract with an inflation and a burn and over a BFA genesis.
-/

namespace Rgb.Examples.ContractDataScenario

open Rgb Rgb.Schemas
open Rgb.Examples.StockScenario (bob1 issuer1 wtxid)
open Rgb.Examples.NiaValidation (cid genesis utxoA utxoB t1 otherCid)

/-! ## The NIA transfer -/

def bobData : ContractData := (bob1.contractData cid).toOption.get!
def tentative (t : Txid) : Option WitnessInfo := some ⟨t, .tentative⟩

-- every visible allocation with the witness it is reported under
#guard bobData.state.allocations.map (fun a => (a.outpoint, a.witness, a.state))
  == [(utxoA, none, .amount 1000), (utxoB, some wtxid, .amount 600),
      (⟨wtxid, 1⟩, some wtxid, .amount 400)]
#guard bobData.witnessInfo wtxid == tentative wtxid && bobData.witnessInfo utxoA.txid == none
-- globals by name or type; a name the schema lacks reads none
#guard bobData.global "issuedSupply" == some [.amount 1000]
#guard bobData.globalRaw gsIssuedSupply == some [.amount 1000] && bobData.global "supply" == none
-- allocations by name, kind and filter
#guard (bobData.fungible "assetOwner" (AssignmentsFilter.outpoints [utxoB])).map (·.map (·.state))
  == some [.amount 600]
#guard bobData.rights "assetOwner" .includeAll == some []
#guard bobData.fungible "owner" .includeAll == none
#guard (bobData.outpointAllocations ⟨wtxid, 1⟩).map (·.opout) == [⟨t1.id, osAsset, 1⟩]
#guard (bobData.allocations (AssignmentsFilter.exclude (.outpoints [utxoA]))).length == 2
-- the receiver's history: the payment received
#guard bobData.history (.outpoints [utxoB]) (.witnesses [])
  == some [⟨.received, osAsset, [t1.id], .amount 600, [utxoB], tentative wtxid⟩]
-- the issuer's history in a stash that knows the receiver's share: issued, then sent
#guard bobData.history (.outpoints [utxoA, ⟨wtxid, 1⟩]) (.witnesses [wtxid])
  == some [⟨.issued, osAsset, [genesis.id], .amount 1000, [utxoA], none⟩,
    ⟨.sent, osAsset, [t1.id], .amount 600, [utxoB], tentative wtxid⟩]
-- in the issuer's own stash the receiver's seal is concealed: the change alone is no entry
#guard ((issuer1.contractData cid).toOption.bind
    (·.history (.outpoints [utxoA, ⟨wtxid, 1⟩]) (.witnesses [wtxid])))
  == some [⟨.issued, osAsset, [genesis.id], .amount 1000, [utxoA], none⟩]
-- a witness filter taking genesis state makes rgb-ops panic
#guard bobData.history .includeAll .includeAll == none
-- an unknown contract
#guard (bob1.contractData otherCid).map (·.info)
  == .error (.inconsistency (.contractAbsent otherCid))
-- the NIA wrapper; a wrapper of another schema is not made
def nia1 : NiaWrapper := (NiaWrapper.make? bobData).get!
#guard nia1.spec == some NiaValidation.spec && nia1.contractTerms == some NiaValidation.terms
#guard nia1.totalIssuedSupply == 1000 && (nia1.allocations .includeAll).length == 3
#guard (IfaWrapper.make? bobData).isNone && (CfaWrapper.make? bobData).isNone

/-! ## An IFA contract with an inflation and a burn -/

open Rgb.Examples.SchemaScenarios (ig icid coin wseal amt)

/-- Inflation of 200, with 200 allowance left. -/
def inflateT : Transition :=
  { contractId := icid, transitionType := tsInflation
    globals := OrdMap.ofList [(gsIssuedSupply, [amt 200])]
    inputs := OrdSet.ofList [⟨ig.id, osInflation, 0⟩]
    assignments := OrdMap.ofList
      [(osAsset, .fungible [(wseal 1, ⟨200⟩)]), (osInflation, .fungible [(wseal 2, ⟨200⟩)])] }
/-- A burn of the issued 600. -/
def burnT : Transition :=
  { contractId := icid, transitionType := tsBurn
    globals := OrdMap.ofList [(gsBurnedAsset, [amt 600]), (gsBurnReason, [⟨.burnReason ⟨[7]⟩⟩])]
    inputs := OrdSet.ofList [⟨ig.id, osAsset, 0⟩] }
def ifaFascia : Fascia :=
  let tx := mkTx [coin 1, coin 2] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "a"⟩, ⟨546, .p2wpkh "b"⟩]
  (commitBundles tx [(icid, TransitionBundle.ofTransitions [inflateT, burnT])] 3).toOption.get!
def ifaStock : Stock :=
  (((Stock.importSchema {} ifaRules).consumeGenesis ig).toOption.get!.consumeFascia ifaFascia
    .tentative).toOption.get!
def ifaData : ContractData := (ifaStock.contractData icid).toOption.get!
def ifa1 : IfaWrapper := (IfaWrapper.make? ifaData).get!
def iw : Txid := ifaFascia.witnessId

#guard ifa1.spec == some SchemaScenarios.spec && ifa1.contractTerms == some SchemaScenarios.terms
-- issuances latest first, their total, the maximum supply
#guard ifa1.issuanceAmounts == [200, 600] && ifa1.totalIssuedSupply == 800 && ifa1.maxSupply == 1000
-- burns by assignment type; a type no burn global records reads none
#guard ifa1.burnAmounts osAsset == some [600] && ifa1.totalBurned osAsset == some 600
#guard ifa1.burnAmounts osInflation == some [] && ifa1.burnAmounts osLink == none
#guard ifa1.burnReasons == [⟨[7]⟩] && ifa1.rejectListUrl == none
-- asset and inflation allocations
#guard (ifa1.allocations .includeAll).map (fun a => (a.outpoint, a.state))
  == [(coin 1, .amount 600), (⟨iw, 1⟩, .amount 200)]
#guard (ifa1.inflationAllocations .includeAll).map (fun a => (a.outpoint, a.state))
  == [(coin 2, .amount 400), (⟨iw, 2⟩, .amount 200)]
#guard ifa1.linkTo == .ok none && ifa1.linkFrom == .ok none
-- the genesis link right, as a non-fungible entry
#guard ifaData.history (.outpoints [coin 3]) (.witnesses [])
  == some [⟨.issued, osLink, [ig.id], .void, [coin 3], none⟩]
-- received asset and inflation allowance in one fungible entry make rgb-ops panic
#guard ifaData.history (.outpoints [⟨iw, 1⟩]) (.witnesses []) != none
#guard ifaData.history (.outpoints [⟨iw, 1⟩, ⟨iw, 2⟩]) (.witnesses []) == none

/-! ## A BFA genesis -/

open Rgb.Examples.SchemaScenarios (bg bcid bridge)

def bfa1 : BfaWrapper :=
  (BfaWrapper.make? (((Stock.importSchema {} bfaRules).consumeGenesis bg).toOption.get!.contractData
    bcid).toOption.get!).get!
#guard bfa1.ticker == some ⟨"₿TC"⟩ && bfa1.name == some ⟨"Bridged"⟩ && bfa1.details == none
#guard bfa1.precision == some .indivisible && bfa1.bridgeLocation == some (.evm bridge)
#guard bfa1.totalIssuedSupply == 0 && bfa1.burnAmounts == [] && bfa1.rejectList == none
#guard ((bfa1.mintRights .includeAll).map (·.length)) == some 2 && bfa1.linkFrom == .ok none

end Rgb.Examples.ContractDataScenario
