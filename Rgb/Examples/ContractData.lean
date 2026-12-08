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
/-- The error of a failed read. -/
def errorOf {α : Type} : Except ContractError α → Option ContractError
  | .error e => some e
  | .ok _ => none
/-- The contract data with its snapshot's globals replaced. -/
def withGlobals (d : ContractData) (g : List (GlobalStateType × List RevealedData)) :
    ContractData :=
  { d with state := { d.state with globals := g } }

-- every visible allocation with the witness it is reported under
#guard bobData.state.allocations.map (fun a => (a.outpoint, a.witness, a.state))
  == [(utxoA, none, .amount 1000), (utxoB, some wtxid, .amount 600),
      (⟨wtxid, 1⟩, some wtxid, .amount 400)]
#guard bobData.witnessInfo wtxid == tentative wtxid && bobData.witnessInfo utxoA.txid == none
-- globals by name or type; rgb-ops panics on a name or type the schema lacks, a type the
-- snapshot lacks and a value that does not decode as its type
#guard bobData.global "issuedSupply" == .ok [.amount 1000]
#guard bobData.globalRaw gsIssuedSupply == .ok [.amount 1000]
#guard bobData.global "supply" == .error (.panic "cannot find global with the given name")
#guard bobData.globalRaw gsBurnedAsset
  == .error (.panic "cannot find type ID in schema global types")
#guard (withGlobals bobData []).globalRaw gsIssuedSupply == .error (.panic
  "cannot find type ID in global state: UnknownType(UnknownGlobalStateType(GlobalStateType(2010)))")
#guard (withGlobals bobData [(gsIssuedSupply, [⟨.burnReason ⟨[7]⟩⟩])]).globalRaw gsIssuedSupply
  == .error (.panic "unvalidated contract data in store")
-- allocations by name, kind and filter
#guard (bobData.fungible "assetOwner" (AssignmentsFilter.outpoints [utxoB])).map (·.map (·.state))
  == .ok [.amount 600]
#guard bobData.rights "assetOwner" .includeAll == .ok []
#guard bobData.fungible "owner" .includeAll
  == .error (.panic "cannot find assignment with the given name")
#guard (bobData.outpointAllocations ⟨wtxid, 1⟩).map (·.opout) == [⟨t1.id, osAsset, 1⟩]
#guard (bobData.allocations (AssignmentsFilter.exclude (.outpoints [utxoA]))).length == 2
-- the receiver's history: the payment received
#guard bobData.history (.outpoints [utxoB]) (.witnesses [])
  == .ok [⟨.received, osAsset, [t1.id], .amount 600, [utxoB], tentative wtxid⟩]
-- a fungible entry's amount saturates at the largest `u64`
#guard (ContractData.fungibleOp .received none ([0, 1].map fun i =>
    ⟨⟨t1.id, osAsset, i⟩, utxoB, .amount 18446744073709551615, none, none⟩)).map (·.state)
  == .ok (.amount 18446744073709551615)
-- a witness the snapshot does not rank makes rgb-ops panic
#guard ({ bobData with state := { bobData.state with witnessOrds := [] } }).history
    (.outpoints [utxoB]) (.witnesses [])
  == .error (.panic "witness id was returned from the contract state above, so it must be there")
-- the issuer's history in a stash that knows the receiver's share: issued, then sent
#guard bobData.history (.outpoints [utxoA, ⟨wtxid, 1⟩]) (.witnesses [wtxid])
  == .ok [⟨.issued, osAsset, [genesis.id], .amount 1000, [utxoA], none⟩,
    ⟨.sent, osAsset, [t1.id], .amount 600, [utxoB], tentative wtxid⟩]
-- in the issuer's own stash the receiver's seal is concealed: the change alone is no entry
#guard ((issuer1.contractData cid).toOption.map
    (·.history (.outpoints [utxoA, ⟨wtxid, 1⟩]) (.witnesses [wtxid])))
  == some (.ok [⟨.issued, osAsset, [genesis.id], .amount 1000, [utxoA], none⟩])
-- a witness filter taking genesis state makes rgb-ops panic
#guard bobData.history .includeAll .includeAll
  == .error (.panic "all empty witnesses must be already filtered out by wallet.filter_witness()")
-- an unknown contract
#guard (bob1.contractData otherCid).map (·.info)
  == .error (.inconsistency (.contractAbsent otherCid))
-- the NIA wrapper; rgb-schemas panics on a wrapper of another schema and on a missing value
def nia1 : NiaWrapper := (NiaWrapper.make bobData).toOption.get!
#guard nia1.spec == .ok NiaValidation.spec && nia1.contractTerms == .ok NiaValidation.terms
#guard nia1.totalIssuedSupply == .ok 1000 && (nia1.allocations .includeAll).length == 3
#guard errorOf (IfaWrapper.make bobData) == some (.panic "the provided schema is not IFA")
#guard errorOf (CfaWrapper.make bobData) == some (.panic "the provided schema is not CFA")
#guard (NiaWrapper.mk (withGlobals bobData (bobData.state.globals.map fun (t, vs) =>
    (t, if t == gsNominal then [] else vs)))).spec
  == .error (.panic "NIA requires global state `spec` to have at least one item")

/-! ## An IFA contract with an inflation and a burn -/

open Rgb.Examples.SchemaScenarios (ig icid coin wseal amt)

/-- Inflation of 200, with 200 allowance left. -/
def inflateT : Transition :=
  { contractId := icid, transitionType := tsInflation
    globals := OrdMap.ofList [(gsIssuedSupply, [amt 200])]
    inputs := OrdSet.ofList [⟨ig.id, osInflation, 0⟩]
    assignments := OrdMap.ofList
      [(osAsset, .fungible [(wseal 1, ⟨200⟩)]), (osInflation, .fungible [(wseal 2, ⟨200⟩)])] }
/-- A 32-byte burn reason. -/
def reason : BurnReason := ⟨List.replicate 32 7⟩
/-- A burn of the issued 600. -/
def burnT : Transition :=
  { contractId := icid, transitionType := tsBurn
    globals := OrdMap.ofList [(gsBurnedAsset, [amt 600]), (gsBurnReason, [⟨.burnReason reason⟩])]
    inputs := OrdSet.ofList [⟨ig.id, osAsset, 0⟩] }
def ifaFascia : Fascia :=
  let tx := mkTx [coin 1, coin 2] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "a"⟩, ⟨546, .p2wpkh "b"⟩]
  (commitBundles tx [(icid, TransitionBundle.ofTransitions [inflateT, burnT])] 3).toOption.get!
def ifaStock : Stock :=
  (((Stock.importSchema {} ifaRules).consumeGenesis ig).toOption.get!.consumeFascia ifaFascia
    .tentative).toOption.get!
def ifaData : ContractData := (ifaStock.contractData icid).toOption.get!
def ifa1 : IfaWrapper := (IfaWrapper.make ifaData).toOption.get!
def iw : Txid := ifaFascia.witnessId

#guard ifa1.spec == .ok SchemaScenarios.spec && ifa1.contractTerms == .ok SchemaScenarios.terms
-- issuances latest first, their total, the maximum supply
#guard ifa1.issuanceAmounts == .ok [200, 600] && ifa1.totalIssuedSupply == .ok 800
#guard ifa1.maxSupply == .ok 1000
-- burns by assignment type; rgb-schemas panics on a type no burn global records
#guard ifa1.burnAmounts osAsset == .ok [600] && ifa1.totalBurned osAsset == .ok 600
#guard ifa1.burnAmounts osInflation == .ok []
#guard ifa1.burnAmounts osLink == .error (.panic "unexpected assignment type 4012")
#guard ifa1.burnReasons == .ok [reason] && ifa1.rejectListUrl == .ok none
-- asset and inflation allocations
#guard (ifa1.allocations .includeAll).map (fun a => (a.outpoint, a.state))
  == [(coin 1, .amount 600), (⟨iw, 1⟩, .amount 200)]
#guard (ifa1.inflationAllocations .includeAll).map (fun a => (a.outpoint, a.state))
  == [(coin 2, .amount 400), (⟨iw, 2⟩, .amount 200)]
#guard ifa1.linkTo == .ok (.ok none) && ifa1.linkFrom == .ok (.ok none)
-- a link global holding one contract gives it; two are `MultipleValues`
#guard singleContractId (withGlobals ifaData [(gsLinkedToContract, [⟨.contractId icid.d⟩])])
  "linkedToContract" == .ok (.ok (some icid))
#guard singleContractId (withGlobals ifaData
    [(gsLinkedToContract, [⟨.contractId icid.d⟩, ⟨.contractId icid.d⟩])]) "linkedToContract"
  == .ok (.error .multipleValues)
-- the genesis link right, as a non-fungible entry
#guard ifaData.history (.outpoints [coin 3]) (.witnesses [])
  == .ok [⟨.issued, osLink, [ig.id], .void, [coin 3], none⟩]
-- received asset and inflation allowance in one fungible entry fail rgb-ops' type assertion
#guard ifaData.history (.outpoints [⟨iw, 1⟩]) (.witnesses [])
  == .ok [⟨.received, osAsset, [inflateT.id], .amount 200, [⟨iw, 1⟩], tentative iw⟩]
#guard ifaData.history (.outpoints [⟨iw, 1⟩, ⟨iw, 2⟩]) (.witnesses [])
  == .error (.panic
    "assertion `left == right` failed\n  left: AssignmentType(4000)\n right: AssignmentType(4010)")

/-! ## A BFA genesis -/

open Rgb.Examples.SchemaScenarios (bg bcid bridge)

def bfaData : ContractData :=
  (((Stock.importSchema {} bfaRules).consumeGenesis bg).toOption.get!.contractData
    bcid).toOption.get!
def bfa1 : BfaWrapper := (BfaWrapper.make bfaData).toOption.get!
#guard bfa1.ticker == .ok ⟨"₿TC"⟩ && bfa1.name == .ok ⟨"Bridged"⟩ && bfa1.details == .ok none
#guard bfa1.precision == .ok .indivisible && bfa1.bridgeLocation == .ok (.evm bridge)
#guard bfa1.totalIssuedSupply == .ok 0 && bfa1.burnAmounts == .ok [] && bfa1.rejectList == .ok none
-- a total saturates at the largest `u64`
#guard (BfaWrapper.mk (withGlobals bfaData
    [(gsIssuedSupply, [amt 18446744073709551615, amt 1])])).totalIssuedSupply
  == .ok 18446744073709551615
#guard ((bfa1.mintRights .includeAll).map (·.length)) == .ok 2 && bfa1.linkFrom == .ok (.ok none)
#guard (BfaWrapper.mk (withGlobals bfaData (bfaData.state.globals.map fun (t, vs) =>
    (t, if t == gsBridgeLocation then [] else vs)))).bridgeLocation
  == .error (.panic "BFA requires global state `bridgeLocation` to have one item")

/-! ## A bundle under two witnesses -/

open Rgb.Examples.StockScenario (twoW fp fpRbf pa)

/-- Where `pa`'s allocation is listed in `s`, with the witness it is reported under. -/
def paAt (s : Stock) : Except StockError (List (Outpoint × Option Txid)) :=
  (s.contractState cid).map fun st =>
    (st.allocations.filter (·.opout.op == pa.id)).map fun a => (a.outpoint, a.witness)
def onW (t : Txid) : Outpoint × Option Txid := (⟨t, 1⟩, some t)
def minedAt5 : WitnessOrd := .mined ⟨.bitcoin, 5, 1700000000⟩
-- a seal on the witness is listed once per valid witness, best first: mined, then by txid
#guard paAt twoW == .ok [onW fp.witnessId, onW fpRbf.witnessId]
#guard paAt (twoW.upsertWitness fpRbf.witnessId minedAt5)
  == .ok [onW fpRbf.witnessId, onW fp.witnessId]
-- an archived witness is left out
#guard paAt (twoW.upsertWitness fp.witnessId .archived) == .ok [onW fpRbf.witnessId]

end Rgb.Examples.ContractDataScenario
