import Rgb.Ops.Stock
import Rgb.Examples.Validation

/-!
# Stash scenarios

The issuer's and the receiver's stashes through one transfer: import, fascia,
composition, acceptance, and what a reorganisation does to visible state; the seal
witnesses and SPV proofs a stash keeps; the order of a stored and a composed bundle.
-/

namespace Rgb.Examples.StockScenario

open Rgb Rgb.Schemas Rgb.Examples.NiaValidation

/-- The issuer imports the schema and its own issuance. -/
def issuer0 : Stock := (Stock.importSchema {} niaRules).consumeGenesis genesis

-- the issuance is visible on the issuer's output
#guard issuer0.allocationsAt cid [utxoA] == [(utxoA, spendGenesis, .amount 1000)]
#guard issuer0.globalValues cid gsIssuedSupply == [⟨.amount 1000⟩]

/-- The sender's fascia of the transfer, consumed with the witness tentative. -/
def fascia : Fascia := (commitBundles (witnessTx) [(cid, TransitionBundle.ofTransitions [t1])] 5).toOption.get!
def issuer1 : Stock := (issuer0.consumeFascia fascia .tentative).toOption.get!
def wtxid : Txid := fascia.witnessId

-- the change is visible on output 1 of the witness; the receiver's share is concealed
#guard issuer1.allocations cid == [(utxoA, spendGenesis, .amount 1000), (⟨wtxid, 1⟩, ⟨t1.id, osAsset, 1⟩, .amount 400)]
-- the consignment for the receiver: genesis plus the transfer bundle, found by the concealed seal
def toBob : Consignment := (issuer1.consign cid [] [bobSeal.conceal] [] true).toOption.get!
#guard toBob.bundles.length == 1 && toBob.genesis == genesis
-- the same consignment built from the fascia before consuming it
#guard ((issuer0.transferFromFascia cid [] [bobSeal.conceal] [] fascia).map (·.bundles.length)) == .ok 1
-- an output with no state of the contract cannot be requested
#guard (issuer1.consign cid [utxoB] [] [] true) == .error (.inconsistency (.outpointUnknown utxoB cid))

/-- The receiver knows its seal, imports the schema, validates and accepts. -/
def bob0 : Stock := (Stock.importSchema {} niaRules).storeSecretSeal bobSeal
def resolverT : Resolver := (chain.resolver .bitcoinRegtest).withConsignmentTxes [fascia.sealWitness.tx]
def valid : ValidConsignment := (toBob.validate true niaRules resolverT cfg).toOption.get!
def bob1 : Stock := (bob0.consumeConsignment valid resolverT).toOption.get!

-- the receiver sees its 600 on its own output: the seal was revealed with its secret
#guard bob1.allocationsAt cid [utxoB] == [(utxoB, ⟨t1.id, osAsset, 0⟩, .amount 600)]
-- a stash without the schema refuses the consignment
#guard (({} : Stock).consumeConsignment valid resolverT) matches .error (.schemaNotImported _)
-- a consignment whose witness the chain does not know is stale
#guard (bob0.consumeConsignment valid (chain.resolver .bitcoinRegtest)) matches .error .absentValidWitness

/-! ## Reorganisation -/

def chainMined : Chain := ((chain.broadcast fascia.sealWitness.tx).toOption.getD chain).mine
def bob2 : Stock := (bob1.updateWitnesses (chainMined.resolver .bitcoinRegtest)).1
-- once mined, the witness status follows the chain
#guard bob2.ord? wtxid == some (.mined ⟨3, 1700001200⟩)
-- the block is dropped and the transaction evicted: the witness is archived and the state disappears
def chainGone : Chain := (chainMined.rollback 1).evict wtxid
def bob3 : Stock := (bob2.updateWitnesses (chainGone.resolver .bitcoinRegtest)).1
#guard bob3.ord? wtxid == some .archived
#guard bob3.allocationsAt cid [utxoB] == []
#guard bob3.invalidOps.contains t1.id
-- mined again: the state comes back
def bob4 : Stock := (bob3.updateWitnesses (chainMined.resolver .bitcoinRegtest)).1
#guard bob4.allocationsAt cid [utxoB] == [(utxoB, ⟨t1.id, osAsset, 0⟩, .amount 600)]
#guard !bob4.invalidOps.contains t1.id

/-! ## Consignment ids -/

/-- The transfer with an SPV proof of one sibling hash `d`. -/
def withSibling (d : Digest) : Consignment :=
  { toBob with bundles := toBob.bundles.map fun (w : WitnessBundle) =>
      { w with spvProof := some ⟨3, 0, [d]⟩ } }
-- the consignment id commits to all a consignment holds: two hashes with the same 32-bit text
-- give two ids
#guard (Digest.short ⟨Tag.operation, "c202881"⟩ == Digest.short ⟨Tag.operation, "c874990"⟩)
#guard (withSibling ⟨Tag.operation, "c202881"⟩).consignmentId
  != (withSibling ⟨Tag.operation, "c874990"⟩).consignmentId

/-! ## Seal witnesses -/

-- a witness from a consignment keeps the block of its anchor: the commitment, no entropy
#guard (bob1.witness? wtxid).map (fun w => (w.mpcBlock.commitment, w.mpcBlock.entropy))
  == some (fascia.sealWitness.mpcBlock.commitment, none)
-- copies of a witness merge only with equal DBC proofs and MPC commitments
#guard (issuer1.consumeWitness
    { fascia.sealWitness with dbcProof := .tapret { internalKey := "k" } })
  matches .error (.witnessMerge .dbcMismatch)
#guard (issuer1.consumeWitness { fascia.sealWitness with
    mpcBlock := { fascia.sealWitness.mpcBlock with commitment := wtxid.d } })
  matches .error (.witnessMerge (.mpcMismatch _))

/-! ## SPV proofs the stash stores -/

def r3 : Resolver := chainMined.resolver .bitcoinRegtest
def spv : Option SpvProof := chainMined.spvProof? wtxid
/-- Validate the transfer carrying `p` on the mined chain, then accept it with `r`. -/
def acceptWith (p : Option SpvProof) (r : Resolver := r3) (s : Stock := bob0) :
    Except StockError Stock :=
  let c : Consignment :=
    { toBob with bundles := toBob.bundles.map fun (w : WitnessBundle) => { w with spvProof := p } }
  s.consumeConsignment (c.validate true niaRules r3 cfg).toOption.get! r
def storedSpv (r : Except StockError Stock) : Except StockError (Option SpvProof) :=
  r.map fun s => (s.witness? wtxid).bind (·.spvProof)
def bobS : Stock := (acceptWith spv).toOption.get!

-- a proof the chain confirms is stored; one it refutes is not
#guard (bobS.witness? wtxid).bind (·.spvProof) == spv && spv.isSome
def badSpv : Option SpvProof := spv.map fun p => { p with pos := p.pos + 1 }
#guard storedSpv (acceptWith badSpv) == .ok none
-- nor one a resolver without block headers cannot check, unless the stash holds it already
def noHeaders : Resolver := { r3 with getBlockHeader := fun _ => .error .notSupported }
#guard storedSpv (acceptWith spv noHeaders) == .ok none
#guard storedSpv (acceptWith spv noHeaders bobS) == .ok spv
-- a resolver that fails to give the header fails the acceptance
def downHeaders : Resolver :=
  { r3 with getBlockHeader := fun _ => .error (.resolverIssue none "down") }
#guard storedSpv (acceptWith spv downHeaders)
  == .error (.witnessUnresolved wtxid (.resolverIssue none "down"))
-- a reorg puts another block at the witness's height: the stored proof is refuted and dropped,
-- by an update and by an acceptance, and the resolver gives the position
def chainReorg : Chain := ((chainMined.rollback 1).fund (.p2wpkh "x") 1 9).1
def bobR : Stock × List Txid := bobS.updateWitnesses (chainReorg.resolver .bitcoinRegtest)
#guard bobR.2 == [] && (bobR.1.witness? wtxid).bind (·.spvProof) == none
#guard bobR.1.ord? wtxid == some (.mined ⟨3, 1700001800⟩)
#guard storedSpv (acceptWith spv (chainReorg.resolver .bitcoinRegtest) bobS) == .ok none
-- an update whose header read fails reports the witness and keeps its status and proof
#guard (bobS.updateWitnesses downHeaders).2 == [wtxid]
#guard ((bobS.updateWitnesses downHeaders).1.witness? wtxid).bind (·.spvProof) == spv

/-! ## Bundle order -/

/-- A second transition in the same bundle, spending the change of the first. -/
def t2 : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := [⟨t1.id, osAsset, 1⟩]
    assignments :=
      OrdMap.ofList [(osAsset, .fungible [(.revealed (GraphSeal.witnessVout 2 9), ⟨400⟩)])] }
def fascia2 : Fascia :=
  (commitBundles witnessTx [(cid, TransitionBundle.ofTransitions [t1, t2])] 5).toOption.get!
/-- The fascia with the bundle's known transitions child first. -/
def fascia2r : Fascia := { fascia2 with bundles := fascia2.bundles.mapValues fun b =>
  { b with knownTransitions := b.knownTransitions.reverse } }
def issuer2 : Stock := (issuer0.consumeFascia fascia2r .tentative).toOption.get!
def opids2 (b : TransitionBundle) : List OpId := b.knownTransitions.map (·.opid)

-- the stash stores a bundle as it comes; a consignment reveals its transitions parents first
#guard (issuer2.bundles.map fun (_, b) => opids2 b) == [[t2.id, t1.id]]
#guard ((issuer2.consign cid [⟨fascia2.witnessId, 2⟩] [] [] true).map fun c =>
    c.bundles.map fun w => opids2 w.bundle) == .ok [[t1.id, t2.id]]

end Rgb.Examples.StockScenario
