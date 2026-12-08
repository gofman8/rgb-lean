import Rgb.Ops.Stock
import Rgb.Examples.Validation

/-!
# Stash scenarios

The issuer's and the receiver's stashes through one transfer: import, fascia,
composition, acceptance, and what a reorganisation does to visible state; the seal
witnesses and SPV proofs a stash keeps; the order of a stored and a composed bundle.
Then: ancestors spending several outputs of one parent, merge-revealed copies, stale
consignments, invalidation of later descendants, SPV proofs a composition retrieves,
bundles of one height, revalidation, transfers under a named witness and their DAG, unsafe
history, SPV proofs stored one by one, schemata, fascia bundles out of order, and contract state.
-/

namespace Rgb.Examples.StockScenario

open Rgb Rgb.Schemas Rgb.Examples.NiaValidation

/-- The issuer imports the schema and its own issuance. -/
def issuer0 : Stock := ((Stock.importSchema {} niaRules).consumeGenesis genesis).toOption.get!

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
def toBob : Consignment := (issuer1.consign cid [] [bobSeal.conceal] [] true).toOption.get!.1
#guard toBob.bundles.length == 1 && toBob.genesis == genesis
-- the same consignment built from the fascia before consuming it
#guard ((issuer0.transferFromFascia cid [] [bobSeal.conceal] [] fascia).map (·.1.bundles.length))
  == .ok 1
-- an output with no state of the contract cannot be requested
#guard ((issuer1.consign cid [utxoB] [] [] true).map (·.1))
  == .error (.inconsistency (.outpointUnknown utxoB cid))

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

def chainMined : Chain :=
  ((chain.broadcast (chain.ownerSigned fascia.sealWitness.tx)).toOption.getD chain).mine
def bob2 : Stock := (bob1.updateWitnesses (chainMined.resolver .bitcoinRegtest)).1
-- once mined, the witness status follows the chain
#guard bob2.ord? wtxid == some (.mined ⟨.bitcoin, 3, 1700001200⟩)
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
    mpcBlock := { fascia.sealWitness.mpcBlock with cofactor := 7 } })
  matches .error (.witnessMerge (.mpcMismatch (.unrelatedBlocks _ _)))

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
#guard bobR.1.ord? wtxid == some (.mined ⟨.bitcoin, 3, 1700001800⟩)
#guard storedSpv (acceptWith spv (chainReorg.resolver .bitcoinRegtest) bobS) == .ok none
-- an update whose header read fails reports the witness and keeps its status and proof
#guard (bobS.updateWitnesses downHeaders).2 == [wtxid]
#guard ((bobS.updateWitnesses downHeaders).1.witness? wtxid).bind (·.spvProof) == spv
-- the status stays mined in its block, also when the resolver gives the witness another block
def downReorg : Resolver :=
  { chainReorg.resolver .bitcoinRegtest with getBlockHeader := downHeaders.getBlockHeader }
#guard bobS.ord? wtxid == some (.mined ⟨.bitcoin, 3, 1700001200⟩) &&
  [downHeaders, downReorg].all fun r =>
  (bobS.updateWitnesses r).2 == [wtxid] && (bobS.updateWitnesses r).1.ord? wtxid == bobS.ord? wtxid

/-! ## Bundle order -/

/-- A second transition in the same bundle, spending the change of the first. -/
def t2 : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := OrdSet.ofList [⟨t1.id, osAsset, 1⟩]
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
#guard ((issuer2.consign cid [⟨fascia2.witnessId, 2⟩] [] [] true).map fun (c, _) =>
    c.bundles.map fun w => opids2 w.bundle) == .ok [[t1.id, t2.id]]

/-! ## Ancestors spending several outputs of one parent -/

/-- A fascia of one transition, its witness spending `prev`. -/
def fasciaOf (prev : Outpoint) (t : Transition) (e : UInt64) : Fascia :=
  let tx := mkTx [prev] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "issuer"⟩]
  (commitBundles tx [(cid, TransitionBundle.ofTransitions [t])] e).toOption.get!
/-- A transfer of `ins` to amounts on output 1 of its witness, each with a blinding. -/
def onWitness (ins : List Opout) (outs : List (UInt64 × UInt64)) : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := OrdSet.ofList ins
    assignments := OrdMap.ofList [(osAsset, .fungible
      (outs.map fun (b, a) => (.revealed (GraphSeal.witnessVout 1 b), ⟨a⟩)))] }
/-- The three outputs of a transition. -/
def all3 (t : Transition) : List Opout :=
  [⟨t.id, osAsset, 0⟩, ⟨t.id, osAsset, 1⟩, ⟨t.id, osAsset, 2⟩]
def u1 : Transition := onWitness [spendGenesis] [(11, 300), (12, 300), (13, 400)]
def u2 : Transition := onWitness (all3 u1) [(11, 100), (12, 100), (13, 800)]
def u3 : Transition := onWitness (all3 u2) [(14, 1000)]
def fu1 : Fascia := fasciaOf utxoA u1 1
def fu2 : Fascia := fasciaOf ⟨fu1.witnessId, 1⟩ u2 2
def fu3 : Fascia := fasciaOf ⟨fu2.witnessId, 1⟩ u3 3
def chained : Stock :=
  [fu1, fu2, fu3].foldl (fun s f => (s.consumeFascia f .tentative).toOption.get!) issuer0
def toU3 : Consignment := (chained.consign cid [⟨fu3.witnessId, 1⟩] [] [] true).toOption.get!.1

-- every ancestor is consigned, however often a child spends from it: the history is valid
#guard toU3.bundles.length == 3
#guard (toU3.validate true niaRules ((chain.resolver .bitcoinRegtest).withConsignmentTxes
  [fu1.sealWitness.tx, fu2.sealWitness.tx, fu3.sealWitness.tx]) cfg) matches .ok _
/-- Two halves of the issuance, on outputs 1 and 2 of the witness. -/
def w1 : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := OrdSet.ofList [spendGenesis]
    assignments := OrdMap.ofList [(osAsset, .fungible
      [(.revealed (GraphSeal.witnessVout 1 61), ⟨500⟩),
       (.revealed (GraphSeal.witnessVout 2 62), ⟨500⟩)])] }
def fw1 : Fascia :=
  let tx := mkTx [utxoA] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "a"⟩, ⟨546, .p2wpkh "b"⟩]
  (commitBundles tx [(cid, TransitionBundle.ofTransitions [w1])] 1).toOption.get!
def w2 : Transition := onWitness [⟨w1.id, osAsset, 0⟩] [(63, 500)]
def w3 : Transition := onWitness [⟨w1.id, osAsset, 1⟩] [(64, 100), (65, 100), (66, 300)]
/-- Spends `w2`'s output, then the three outputs of `w3`. -/
def w4 : Transition := onWitness (⟨w2.id, osAsset, 0⟩ :: all3 w3) [(67, 1000)]
def fw2 : Fascia := fasciaOf ⟨fw1.witnessId, 1⟩ w2 2
def fw3 : Fascia := fasciaOf ⟨fw1.witnessId, 2⟩ w3 3
def fw4 : Fascia :=
  let tx := mkTx [⟨fw2.witnessId, 1⟩, ⟨fw3.witnessId, 1⟩] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "c"⟩]
  (commitBundles tx [(cid, TransitionBundle.ofTransitions [w4])] 4).toOption.get!
def toW4 : Consignment :=
  (([fw1, fw2, fw3, fw4].foldl (fun s f => (s.consumeFascia f .tentative).toOption.get!) issuer0)
    |>.consign cid [⟨fw4.witnessId, 1⟩] [] [] true).toOption.get!.1

-- repeated inputs met on the way do not cut the walk short
#guard toW4.bundles.length == 4
#guard (toW4.validate true niaRules ((chain.resolver .bitcoinRegtest).withConsignmentTxes
  [fw1.sealWitness.tx, fw2.sealWitness.tx, fw3.sealWitness.tx, fw4.sealWitness.tx]) cfg)
  matches .ok _

/-! ## Merge-revealed copies -/

/-- The issuance with its seal concealed: the same operation. -/
def concealedGenesis : Genesis := { genesis with
  assignments := genesis.assignments.mapValues (TypedAssigns.mapSeals BuilderSeal.conceal) }
#guard concealedGenesis.id == genesis.id && concealedGenesis != genesis
-- a stored genesis takes the seals another copy reveals
#guard ((((Stock.importSchema {} niaRules).consumeGenesis concealedGenesis).bind
  (·.consumeGenesis genesis)).map (·.genesis? cid)) == .ok (some genesis)
/-- Bob pays his 600 back to the issuer, on output 1 of his witness. -/
def tBack : Transition := onWitness [⟨t1.id, osAsset, 0⟩] [(9, 600)]
def fasciaBack : Fascia := fasciaOf utxoB tBack 7
def back : Outpoint := ⟨fasciaBack.witnessId, 1⟩
def toIssuer : Consignment :=
  (((bob1.consumeFascia fasciaBack .tentative).toOption.get!).consign cid [back] [] [] true)
    |>.toOption.get!.1
def rBack : Resolver := (chain.resolver .bitcoinRegtest).withConsignmentTxes
  [fascia.sealWitness.tx, fasciaBack.sealWitness.tx]
def issuerBack : Stock :=
  (issuer1.consumeConsignment (toIssuer.validate true niaRules rBack cfg).toOption.get! rBack)
    |>.toOption.get!
def bundle1 : BundleId := (TransitionBundle.ofTransitions [t1]).bundleId
/-- Which seals of the first transfer's stored copy are revealed. -/
def seals1 (s : Stock) : Option (List Bool) :=
  (((s.bundle? bundle1).bind (·.transition? t1.id)).bind (·.assignments.find? osAsset)).map
    (·.seals.map BuilderSeal.isRevealed)

-- the issuer's stored transfer takes Bob's revealed seal, so its history of that 600 is valid
#guard seals1 issuer1 == some [false, true] && seals1 issuerBack == some [true, true]
#guard ((issuerBack.consign cid [back] [] [] true).toOption.get!.1.validate true niaRules rBack cfg)
  matches .ok _
/-- The transfer's fascia with its transition signed by `k`. -/
def signedFascia (k : String) : Fascia :=
  let sign (kt : KnownTransition) : KnownTransition :=
    { kt with transition := { kt.transition with signature := some (Signature.sign k default) } }
  { fascia with bundles := fascia.bundles.mapValues fun b =>
      { b with knownTransitions := b.knownTransitions.map sign } }
-- copies signed by different keys do not merge
#guard (((issuer1.consumeFascia (signedFascia "k1") .tentative).bind
  (·.consumeFascia (signedFascia "k2") .tentative)).map fun _ => ())
  == .error (.mergeReveal (.signatureMismatch t1.id))
/-- Another bundle holding the first transfer. -/
def otherBundle : TransitionBundle :=
  { inputMap := (TransitionBundle.ofTransitions [t1]).inputMap.insert ⟨genesis.id, osAsset, 5⟩ t1.id
    knownTransitions := [⟨t1.id, t1⟩] }
-- an operation filed under another bundle is refused
#guard ((issuer1.consumeFascia { fascia with bundles := OrdMap.ofList [(cid, otherBundle)] }
  .tentative).map fun _ => ())
  == .error (.inconsistency (.distinctBundleOp t1.id bundle1 otherBundle.bundleId))

/-! ## Stale consignments -/

/-- The transfer bundle under a fee-bumped witness. -/
def fasciaRbf : Fascia :=
  let tx := mkTx [utxoA]
    [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "issuer"⟩, ⟨8000, .p2wpkh "issuer-btc"⟩]
  (commitBundles tx [(cid, TransitionBundle.ofTransitions [t1])] 5).toOption.get!
def validRbf : ValidConsignment :=
  let c : Consignment := { toBob with bundles := (fasciaRbf.witnessBundle? cid).toList }
  let r := (chain.resolver .bitcoinRegtest).withConsignmentTxes [fasciaRbf.sealWitness.tx]
  (c.validate true niaRules r cfg).toOption.get!
/-- `r`, failing to resolve `t`. -/
def failOn (t : Txid) (r : Resolver) : Resolver :=
  let resolve (x : Txid) : Except WitnessResolverError WitnessStatus :=
    if x == t then .error (.resolverIssue none "down") else r.resolveWitness x
  { r with resolveWitness := resolve }

-- the witness is gone: the stored alternative is asked again, gone too, and the consignment stale
#guard fasciaRbf.witnessId != wtxid
#guard (bob1.consumeConsignment validRbf (chain.resolver .bitcoinRegtest))
  matches .error .absentValidWitness
-- a stored alternative archived by a reorg but mined again keeps the consignment from being
-- stale; the stash stores the consignment witness's status only, so the bundle has no valid
-- witness and Bob's 600 stays hidden
#guard (bob3.consumeConsignment validRbf (chainMined.resolver .bitcoinRegtest)) matches .ok _
def bob3r : Stock :=
  (bob3.consumeConsignment validRbf (chainMined.resolver .bitcoinRegtest)).toOption.get!
#guard bob3r.ord? wtxid == some .archived && bob3r.ord? fasciaRbf.witnessId == some .archived
#guard !bob3r.bundleHasValidWitness bundle1 && bob3r.invalidOps.contains t1.id
#guard bob3r.allocationsAt cid [utxoB] == []
-- an alternative the resolver fails on fails the acceptance
#guard ((bob1.consumeConsignment validRbf (failOn wtxid (chain.resolver .bitcoinRegtest))).map
  fun _ => ()) == .error (.witnessUnresolved wtxid (.resolverIssue none "down"))

/-! ## Invalidation reaching later descendants -/

def tZ : Transition := onWitness [spendGenesis] [(51, 1000)]
def fZ : Fascia := fasciaOf utxoA tZ 1
def tX : Transition := onWitness [⟨tZ.id, osAsset, 0⟩] [(52, 1000)]
def fX : Fascia := fasciaOf ⟨fZ.witnessId, 1⟩ tX 2
def tY : Transition := onWitness [⟨tX.id, osAsset, 0⟩] [(53, 1000)]
def fY : Fascia := fasciaOf ⟨fX.witnessId, 1⟩ tY 3
/-- A resolver knowing only the witness of `f`, in the mempool. -/
def onlyTx (f : Fascia) : Resolver :=
  (chain.resolver .bitcoinRegtest).withConsignmentTxes [f.sealWitness.tx]
def z1 : Stock :=
  ((((issuer0.consumeFascia fZ .tentative).bind (·.consumeFascia fX .tentative)).toOption.get!)
    |>.updateWitnesses (onlyTx fZ)).1
def z2 : Stock := (((z1.consumeFascia fY .tentative).toOption.get!).updateWitnesses (onlyTx fY)).1

-- X's witness is gone: X is invalid
#guard z1.invalidOps.contains tX.id && !z1.invalidOps.contains tZ.id
-- Y is then built on X; once Z's witness is gone too, Z, X and Y are invalid, Y's state hidden
#guard [tZ.id, tX.id, tY.id].all z2.invalidOps.contains
#guard z2.allocationsAt cid [⟨fY.witnessId, 1⟩] == []

/-! ## SPV proofs a composition retrieves -/

-- a mined witness the stash has no proof of gets one from the resolver, returned to be kept
#guard ((bob2.consign cid [utxoB] [] [] true (some chainMined.spvResolver)).map fun (c, ps) =>
  (c.bundles.map (·.spvProof), ps)) == .ok ([spv], [(wtxid, spv.get!)])
#guard ((bob2.storeSpvProofs [(wtxid, spv.get!)]).witness? wtxid).bind (·.spvProof) == spv
-- without a resolver, or with one that has no proof, the bundle carries none
#guard ((bob2.consign cid [utxoB] [] [] true).map fun (c, ps) => (c.bundles.map (·.spvProof), ps))
  == .ok ([none], [])
#guard ((bob2.consign cid [utxoB] [] [] true (some chain.spvResolver)).map fun (c, ps) =>
  (c.bundles.map (·.spvProof), ps)) == .ok ([none], [])
-- a proof the stash holds is not asked for
#guard ((bobS.consign cid [utxoB] [] [] true (some chainMined.spvResolver)).map (·.2)) == .ok []
-- a transfer from a fascia: its ancestors get proofs, the fascia's witness is not mined
#guard ((bob2.transferFromFascia cid [back] [] [] fasciaBack (some chainMined.spvResolver)).map
  fun (c, _) => c.bundles.map (·.spvProof.isSome)) == .ok [true, false]

/-! ## Bundles of one height -/

/-- Two outputs of the issuance, on outputs 1 and 2 of the witness. -/
def v1 : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := OrdSet.ofList [spendGenesis]
    assignments := OrdMap.ofList [(osAsset, .fungible
      [(.revealed (GraphSeal.witnessVout 1 21), ⟨500⟩),
       (.revealed (GraphSeal.witnessVout 2 22), ⟨500⟩)])] }
def gv1 : Fascia :=
  let tx := mkTx [utxoA] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "a"⟩, ⟨546, .p2wpkh "b"⟩]
  (commitBundles tx [(cid, TransitionBundle.ofTransitions [v1])] 1).toOption.get!
def va : Transition := onWitness [⟨v1.id, osAsset, 0⟩] [(31, 500)]
def vb : Transition := onWitness [⟨v1.id, osAsset, 1⟩] [(32, 500)]
def gva : Fascia := fasciaOf ⟨gv1.witnessId, 1⟩ va 2
def gvb : Fascia := fasciaOf ⟨gv1.witnessId, 2⟩ vb 3
/-- The two independent tentative bundles a transition joining `ins` is consigned with. -/
def joined (ins : List Opout) : Except StockError (List BundleId) :=
  let v3 := onWitness ins [(41, 1000)]
  let tx := mkTx [⟨gva.witnessId, 1⟩, ⟨gvb.witnessId, 1⟩] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "c"⟩]
  let g3 := (commitBundles tx [(cid, TransitionBundle.ofTransitions [v3])] 4).toOption.get!
  let st := [gv1, gva, gvb, g3].foldl
    (fun s f => (s.consumeFascia f .tentative).toOption.get!) issuer0
  (st.consign cid [⟨g3.witnessId, 1⟩] [] [] true).map fun (c, _) =>
    ((c.bundles.map (·.bundle.bundleId)).drop 1).take 2
def ab : List Opout := [⟨va.id, osAsset, 0⟩, ⟨vb.id, osAsset, 0⟩]

-- bundles of one height go in bundle id order, whatever order the inputs name them in
#guard joined ab == joined ab.reverse
#guard (joined ab).map (fun l => l.length == 2 && l == l.mergeSort fun x y => compare x y != .gt)
  == .ok true
-- the composition meets `vb`'s bundle first (its input is the larger opout); `va`'s goes first
#guard compare (⟨va.id, osAsset, 0⟩ : Opout) ⟨vb.id, osAsset, 0⟩ == .lt &&
  (joined ab).map (·.head?) == .ok (some (TransitionBundle.ofTransitions [va]).bundleId)
/-- `va` and `vb` in one bundle, under a witness spending both outputs of `v1`. -/
def gab : Fascia :=
  let tx := mkTx [⟨gv1.witnessId, 1⟩, ⟨gv1.witnessId, 2⟩] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "ab"⟩]
  (commitBundles tx [(cid, TransitionBundle.ofTransitions [va, vb])] 2).toOption.get!
/-- The known transitions of that bundle in the consignment of a transition joining `ins`. -/
def revealed (ins : List Opout) : Except StockError (List (List OpId)) :=
  let tx := mkTx [⟨gab.witnessId, 1⟩] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "c"⟩]
  let c := onWitness ins [(42, 1000)]
  let gc := (commitBundles tx [(cid, TransitionBundle.ofTransitions [c])] 4).toOption.get!
  let st := [gv1, gab, gc].foldl
    (fun s f => (s.consumeFascia f .tentative).toOption.get!) issuer0
  (st.consign cid [⟨gc.witnessId, 1⟩] [] [] true).map fun (k, _) =>
    (k.bundles.filter (·.bundle.knows va.id)).map (·.bundle.knownTransitions.map (·.opid))

-- inputs from two transitions of one bundle go on the stack in `Opout` order, the larger popped
-- first: `vb` is revealed, then `va` joins it, however the inputs are listed
#guard revealed ab == .ok [[vb.id, va.id]] && revealed ab.reverse == revealed ab

/-! ## Revalidation -/

/-- Transfers of the outputs of `va` and `vb`. -/
def pa : Transition := onWitness [⟨va.id, osAsset, 0⟩] [(71, 500)]
def pb : Transition := onWitness [⟨vb.id, osAsset, 0⟩] [(72, 500)]
/-- `pa` and `pb` in one bundle, under a witness paying `to`. -/
def fpTo (to : String) : Fascia :=
  let tx := mkTx [⟨gva.witnessId, 1⟩, ⟨gvb.witnessId, 1⟩] [⟨0, .opReturn none⟩, ⟨546, .p2wpkh to⟩]
  (commitBundles tx [(cid, TransitionBundle.ofTransitions [pa, pb])] 5).toOption.get!
def fp : Fascia := fpTo "p"
def fpRbf : Fascia := fpTo "p-rbf"
/-- A resolver knowing the witnesses of `fs`, in the mempool. -/
def knowing (fs : List Fascia) : Resolver :=
  (chain.resolver .bitcoinRegtest).withConsignmentTxes (fs.map (·.sealWitness.tx))
/-- The issuer's stash with `fs` consumed, their witnesses tentative. -/
def withFascias (fs : List Fascia) : Stock :=
  fs.foldl (fun s f => (s.consumeFascia f .tentative).toOption.get!) issuer0
/-- The witness of `pa` and `pb` is gone. -/
def p1 : Stock := ((withFascias [gv1, gva, gvb, fp]).updateWitnesses (knowing [gv1, gva, gvb])).1
/-- A consignment of `pb`, from a stash holding the bundle under the replacement witness. -/
def toPb : Consignment :=
  ((withFascias [gv1, gva, gvb, fpRbf]).consign cid [] [] [pb.id] true).toOption.get!.1
def rPb : Resolver := knowing [gv1, gva, gvb, fpRbf]
def p2 : Stock :=
  (p1.consumeConsignment (toPb.validate true niaRules rPb cfg).toOption.get! rPb).toOption.get!

#guard [pa.id, pb.id].all p1.invalidOps.contains
-- the acceptance revalidates the consignment's operations and the invalid children it reaches
-- from them: `pb` is valid; `pa`, concealed there and spending the valid `va`, stays invalid
#guard toPb.bundles.map (·.bundle.knownTransitions.map (·.opid)) == [[v1.id], [vb.id], [pb.id]]
#guard !p2.invalidOps.contains pb.id && p2.invalidOps.contains pa.id
#guard p2.allocationsAt cid [⟨fpRbf.witnessId, 1⟩]
  == [(⟨fpRbf.witnessId, 1⟩, ⟨pb.id, osAsset, 0⟩, .amount 500)]
-- an update that makes no witness valid leaves `pa` invalid; one making its witness valid does not
#guard (p2.updateWitnesses rPb).1.invalidOps.contains pa.id
#guard !((p2.updateWitnesses (knowing [gv1, gva, gvb, fp, fpRbf])).1.invalidOps.contains pa.id)

/-! ## A transfer under a named witness -/

/-- The bundle of `pa` and `pb` under two tentative witnesses. -/
def twoW : Stock := withFascias [gv1, gva, gvb, fp, fpRbf]
/-- The bundles of a transfer of output 1 of `out`, named `w`, by their witnesses. -/
def underW (st : Stock) (out : Txid) (w : Option Txid) : Except StockError (List Txid) :=
  (st.transfer cid [⟨out, 1⟩] [] [] w).map fun (c, _) => c.bundles.map (·.witnessId)
-- named, the bundle goes under that witness and its seals resolve against it; ancestors keep
-- their own witnesses (`consignment_carries_the_requested_witness`)
#guard [fp, fpRbf].all fun f =>
  underW twoW f.witnessId (some f.witnessId)
    == .ok [gv1.witnessId, gva.witnessId, gvb.witnessId, f.witnessId] &&
  ((twoW.transfer cid [⟨f.witnessId, 1⟩] [] [] (some f.witnessId)).map fun (c, _) =>
    ((c.assignmentsTo [] [⟨f.witnessId, 1⟩]).map (·.witnessId)).eraseDups) == .ok [some f.witnessId]
-- unnamed, the bundle goes under its best witness, the smaller txid of two tentative ones
def bestP : Txid :=
  if compare fp.witnessId fpRbf.witnessId == .lt then fp.witnessId else fpRbf.witnessId
#guard underW twoW fpRbf.witnessId none == underW twoW bestP (some bestP)
-- a named witness anchoring none of the requested bundles leaves them out, inputs too
#guard ((twoW.transfer cid [] [] [pa.id] (some gva.witnessId)).map (·.1.bundles.length)) == .ok 0
#guard ((twoW.transfer cid [] [] [pa.id, va.id] (some gva.witnessId)).map
  (·.1.bundles.map (·.witnessId))) == .ok [gv1.witnessId, gva.witnessId]
-- an archived named witness is refused
def twoWa : Stock := (twoW.updateWitnesses (knowing [gv1, gva, gvb, fp])).1
#guard twoWa.ord? fpRbf.witnessId == some .archived
#guard underW twoWa fpRbf.witnessId (some fpRbf.witnessId) == .error .absentValidWitness
#guard underW twoWa fp.witnessId (some fp.witnessId)
  == .ok [gv1.witnessId, gva.witnessId, gvb.witnessId, fp.witnessId]
-- the DAG of the composed history: genesis registered, each transition connected once
#guard ((twoW.transferWithDag cid [⟨fp.witnessId, 1⟩] [] [] (some fp.witnessId)).map (·.2.1))
  == .ok [⟨genesis.id, []⟩, ⟨v1.id, [(spendGenesis, genesis.id)]⟩,
    ⟨va.id, [(⟨v1.id, osAsset, 0⟩, v1.id)]⟩, ⟨vb.id, [(⟨v1.id, osAsset, 1⟩, v1.id)]⟩,
    ⟨pa.id, [(⟨va.id, osAsset, 0⟩, va.id)]⟩, ⟨pb.id, [(⟨vb.id, osAsset, 0⟩, vb.id)]⟩]
-- the DAG of a transfer from a fascia: its bundle after the stash's
#guard ((withFascias [gv1, gva, gvb]).transferFromFasciaWithDag cid [⟨fp.witnessId, 1⟩] [] []
  fp).map (·.2.1.map (·.opid)) == .ok [genesis.id, v1.id, va.id, vb.id, pa.id, pb.id]

/-! ## Unsafe history -/

/-- The unsafe history of one contract: heights and their witnesses. -/
def hist (hs : List (Nat × List Txid)) : Stock.UnsafeHistory :=
  let byHeight : OrdMap Nat (OrdSet Txid) :=
    OrdMap.ofList (hs.map fun p => (p.1, OrdSet.ofList p.2))
  OrdMap.ofList [(cid, byHeight)]
-- tentative witnesses count at height 0, each bundle once, genesis ending the walk
#guard twoW.outpointUnsafeHistory ⟨gva.witnessId, 1⟩ 1
  == .ok (hist [(0, [gva.witnessId, gv1.witnessId])])
#guard twoW.outpointUnsafeHistory ⟨fp.witnessId, 1⟩ 1
  == .ok (hist [(0, [bestP, gva.witnessId, gvb.witnessId, gv1.witnessId])])
-- a mined witness counts at its height when above the safe height
#guard bob2.outpointUnsafeHistory utxoB 2 == .ok (hist [(3, [wtxid])])
#guard bob2.outpointUnsafeHistory utxoB 3 == .ok {}
-- genesis state at the outpoint is refused
#guard issuer0.outpointUnsafeHistory utxoA 1 == .error (.inconsistency (.opBundleAbsent genesis.id))
-- an archived ancestor witness, an ancestor bundle without witnesses or without its contract
def bundleV1 : BundleId := (twoW.bundleOf? v1.id).get!
def gv1Archived : Stock :=
  { twoW with ords := twoW.ords.map fun (t, o) => (t, if t == gv1.witnessId then .archived else o) }
def v1NoWitness : Stock :=
  { twoW with bundleWitnesses := twoW.bundleWitnesses.filter (·.1 != bundleV1) }
def v1NoContract : Stock :=
  { twoW with bundleContract := twoW.bundleContract.filter (·.1 != bundleV1) }
#guard gv1Archived.outpointUnsafeHistory ⟨fp.witnessId, 1⟩ 1 == .error .absentValidWitness
#guard v1NoWitness.outpointUnsafeHistory ⟨fp.witnessId, 1⟩ 1
  == .error (.inconsistency (.bundleWitnessUnknown bundleV1))
#guard v1NoContract.outpointUnsafeHistory ⟨fp.witnessId, 1⟩ 1
  == .error (.inconsistency (.bundleContractUnknown bundleV1))

/-! ## SPV proofs stored one by one, schemata -/

-- storing a proof reports a change once; an unknown witness changes nothing
def bobP : Stock × Bool := bob2.storeSpvProof wtxid spv.get!
#guard bobP.2 && !(bobP.1.storeSpvProof wtxid spv.get!).2 &&
  !(bob2.storeSpvProof gv1.witnessId spv.get!).2
#guard (bob2.storeSpvProofsCounted
  [(wtxid, spv.get!), (wtxid, spv.get!), (gv1.witnessId, spv.get!)]).2 == 1
-- the schemata of a stash, by name and id, in schema id order
#guard (issuer0.importSchema ifaRules).schemata ==
  ([⟨nia.schemaId, nia.name⟩, ⟨ifa.schemaId, ifa.name⟩] : List Stock.SchemaInfo).mergeSort
    fun a b => compare a.id b.id != .gt

/-! ## Fascia bundles out of order -/

def bundle2 : BundleId := (TransitionBundle.ofTransitions [t1, t2]).bundleId
-- a transition placed after its child (`ConcealedTransition`, as rgb-ops names it)
#guard ((issuer1.transferFromFascia cid [⟨fascia2.witnessId, 2⟩] [] [] fascia2r).map
  (·.1.bundles.length)) == .error (.concealedTransition bundle2 t1.id)
/-- The fascia with the first transition concealed. -/
def fascia2c : Fascia := { fascia2 with bundles := fascia2.bundles.mapValues fun b =>
  { b with knownTransitions := b.knownTransitions.filter (·.opid != t1.id) } }
-- a transition the bundle conceals (`UnorderedTransition`, as rgb-ops names it)
#guard ((issuer1.transferFromFascia cid [⟨fascia2.witnessId, 2⟩] [] [] fascia2c).map
  (·.1.bundles.length)) == .error (.unorderedTransition bundle2 t1.id)

/-! ## Contract state -/

def state1 : ContractState :=
  ({ contractId := cid, schemaId := genesis.schemaId } : ContractState).addOperation
    (.genesis genesis) none none
-- an operation added twice adds its global values once
#guard (state1.addOperation (.genesis genesis) none none).globalValues gsIssuedSupply
  (fun _ => none) 5 == [⟨.amount 1000⟩]

end Rgb.Examples.StockScenario
