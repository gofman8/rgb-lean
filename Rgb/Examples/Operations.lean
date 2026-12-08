import Rgb.Consensus.Bundle
import Rgb.Schemas.Numbers

/-!
# Operation and bundle scenarios

Checks of ids, seal concealment, disclosures, bundles, type numbers and signatures on
hand-built operations.
-/

namespace Rgb.Examples.Ops

open Rgb Rgb.Schemas

def fundTx : Tx := { inputs := [], outputs := [⟨10000, .p2wpkh "issuer"⟩, ⟨10000, .p2wpkh "issuer"⟩] }
def utxo0 : Outpoint := fundTx.outpoint 0
def utxo1 : Outpoint := fundTx.outpoint 1

def gseal0 : GenesisSeal := ⟨utxo0.txid, utxo0.vout, 11⟩
def schemaId : SchemaId := ⟨Digest.of Tag.schema ["example"]⟩

def genesis : Genesis :=
  { schemaId, timestamp := 1713261744, chainNet := .bitcoinRegtest
    globals := OrdMap.ofList [(gsIssuedSupply, [⟨.amount 1000⟩])]
    assignments := OrdMap.ofList [(osAsset, .fungible [(.revealed gseal0, ⟨1000⟩)])] }

def cid : ContractId := genesis.contractId
def gop : Operation := .genesis genesis

/-- Spend the genesis allocation: 600 to a concealed receiver seal, 400 back to a
witness-output seal of the sender. -/
def receiverSeal : GraphSeal := GraphSeal.ofOutpoint utxo1 77
def changeSeal : GraphSeal := GraphSeal.witnessVout 1 99

def transfer : Transition :=
  { contractId := cid, transitionType := tsTransfer
    inputs := OrdSet.ofList [⟨genesis.id, osAsset, 0⟩]
    assignments := OrdMap.ofList [(osAsset, .fungible
      [(.concealed receiverSeal.conceal, ⟨600⟩), (.revealed changeSeal, ⟨400⟩)])] }

def transferRevealed : Transition :=
  { transfer with assignments := OrdMap.ofList [(osAsset, .fungible
      [(.revealed receiverSeal, ⟨600⟩), (.revealed changeSeal, ⟨400⟩)])] }

-- the contract id is the genesis id
#guard cid.d == genesis.id.d
-- genesis creates one opout; the transfer creates two
#guard gop.opouts.length == 1
#guard (Operation.transition transfer).opouts.length == 2
-- revealing or concealing a seal does not change the operation id
#guard transferRevealed.id == transfer.id
-- any change to committed data changes the id
#guard ({ transfer with nonce := 1 } : Transition).id != transfer.id
#guard ({ transfer with transitionType := tsBurn } : Transition).id != transfer.id
-- the signature is not committed
#guard ({ transfer with signature := some (Signature.sign "issuer" transfer.id.d) } : Transition).id == transfer.id

def bundle : TransitionBundle := TransitionBundle.ofTransitions [transfer]

-- the bundle maps the spent opout to the transfer
#guard bundle.inputMap.find? ⟨genesis.id, osAsset, 0⟩ == some transfer.id
#guard bundle.checkOpidCommitments == .ok ()
-- the bundle id commits to the input map only: hiding the transition keeps it
#guard ({ bundle with knownTransitions := [] } : TransitionBundle).bundleId == bundle.bundleId
-- revealing a transition the input map does not reference is refused
def stranger : Transition := { transfer with nonce := 5 }
#guard (bundle.revealTransition stranger) matches .error (.unrelatedTransition _)
-- revealing an already known transition changes nothing
#guard (bundle.revealTransition transfer).map (·.2) == .ok false
-- a receiver who knows its seal reveals it in the bundle
#guard (bundle.revealSeal receiverSeal).knownTransitions.head?.map (·.transition.assignments)
  == some transferRevealed.assignments

/-- A second transition of the same bundle that spends the first one's change. -/
def chained : Transition :=
  { contractId := cid, transitionType := tsTransfer
    inputs := OrdSet.ofList [⟨transfer.id, osAsset, 1⟩]
    assignments := OrdMap.ofList [(osAsset, .fungible [(.revealed (GraphSeal.witnessVout 2 5), ⟨400⟩)])] }

-- known transitions are sorted so that a parent precedes its child
#guard ((TransitionBundle.ofTransitions [chained, transfer]).sortKnown.knownTransitions.map (·.opid))
  == [transfer.id, chained.id]

/-- A third transition of the bundle, spending another genesis output. -/
def other : Transition :=
  { contractId := cid, transitionType := tsTransfer
    inputs := OrdSet.ofList [⟨genesis.id, osAsset, 1⟩]
    assignments :=
      OrdMap.ofList [(osAsset, .fungible [(.revealed (GraphSeal.witnessVout 3 6), ⟨1⟩)])] }

def opidsOf (b : TransitionBundle) : List OpId := b.knownTransitions.map (·.opid)
def bundle3 : TransitionBundle := TransitionBundle.ofTransitions [chained, other, transfer]
/-- The bundle knowing only `ts`. -/
def knowing (ts : List Transition) : TransitionBundle :=
  { bundle3 with knownTransitions := ts.map fun t => ⟨t.id, t⟩ }

-- the sort is depth first: the parents of a transition go right before it
#guard opidsOf bundle3.sortKnown == [transfer.id, chained.id, other.id]
-- revealing the parent of a known transition sorts again; revealing another one appends it
#guard ((knowing [chained, other]).revealTransition transfer).map (opidsOf ·.1)
  == .ok [transfer.id, chained.id, other.id]
#guard ((knowing [chained, transfer]).revealTransition other).map (opidsOf ·.1)
  == .ok [chained.id, transfer.id, other.id]

def fromTransfer : Opout := ⟨transfer.id, osAsset, 0⟩
def fromOther : Opout := ⟨other.id, osAsset, 0⟩
/-- A transition spending outputs of `transfer` and `other`, its inputs written as `ins`. -/
def bothOf (ins : List Opout) : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := OrdSet.ofList ins
    assignments :=
      OrdMap.ofList [(osAsset, .fungible [(.revealed (GraphSeal.witnessVout 4 8), ⟨601⟩)])] }
/-- That transition with its inputs written in descending `Opout` order. -/
def both : Transition := bothOf [fromOther, fromTransfer]

-- the inputs are a set: written in either order they make one transition, with one id
#guard compare fromTransfer fromOther == .lt && both == bothOf [fromTransfer, fromOther]
-- the parents of a transition go before it in input (`Opout`) order, however they are written
#guard opidsOf (TransitionBundle.ofTransitions [both, transfer, other]).sortKnown
  == [transfer.id, other.id, both.id]
-- transitions that do not spend from each other can change places
#guard opidsOf (TransitionBundle.ofTransitions [both, other, transfer]).sortKnown
  == [transfer.id, other.id, both.id]

-- an operation discloses each revealed seal concealed and every state, by type and position
#guard transfer.disclose ==
  { id := transfer.id, seals := [(⟨osAsset, 1⟩, changeSeal.conceal)]
    fungible := [(⟨osAsset, 0⟩, ⟨600⟩), (⟨osAsset, 1⟩, ⟨400⟩)], data := [] }
-- revealing a seal keeps the id and changes the disclose hash
#guard transferRevealed.disclose.seals.length == 2
#guard transferRevealed.discloseHash != transfer.discloseHash
-- a void assignment discloses its seal and no state
def declared : Transition :=
  { transfer with assignments := OrdMap.ofList [(osLink, .declarative [.revealed changeSeal])] }
#guard (declared.disclose.seals, declared.disclose.fungible, declared.disclose.data)
  == ([(⟨osLink, 0⟩, changeSeal.conceal)], [], [])
-- genesis discloses its seal as a graph seal, which conceals differently
#guard genesis.disclose.seals == [(⟨osAsset, 0⟩, gseal0.toGraph.conceal)]
#guard gseal0.toGraph.conceal != gseal0.conceal
-- a bundle discloses its id and the set of its transitions' disclose hashes
#guard bundle3.disclose == ⟨bundle3.bundleId,
  OrdSet.ofList [chained.discloseHash, other.discloseHash, transfer.discloseHash]⟩
#guard (knowing [transfer, other, chained]).discloseHash == bundle3.discloseHash
-- revealing a seal in a bundle keeps its id and changes its disclose hash
#guard (bundle.revealSeal receiverSeal).bundleId == bundle.bundleId
#guard (bundle.revealSeal receiverSeal).discloseHash != bundle.discloseHash

-- global state, metadata and transition types show in hex, assignment types in decimal
#guard (toString gsNominal, toString msBeforeBlock, toString tsTransfer, toString osAsset)
  == ("0x07D0", "0x03EB", "0x2710", "4000")

-- a signature verifies under its signer's key only, also for two names whose 64-bit hashes
-- collide
def sigA : Signature := Signature.sign "d979ef8c2873e673" transfer.id.d
#guard (Digest.of "secp256k1:pk" [encode "d979ef8c2873e673"]).fingerprint
  == (Digest.of "secp256k1:pk" [encode "ff12095340efacb7"]).fingerprint
#guard sigA.verify (pubkeyOf "d979ef8c2873e673") transfer.id.d
#guard !sigA.verify (pubkeyOf "ff12095340efacb7") transfer.id.d
#guard !sigA.verify (pubkeyOf "d979ef8c2873e673") chained.id.d
-- the key verifies in each encoding secp256k1 parses (uncompressed and hybrid too), not under
-- another prefix
#guard (pubkeyEncodings "d979ef8c2873e673").all (sigA.verify · transfer.id.d)
#guard !sigA.verify (0x05 :: ((pubkeyEncodings "d979ef8c2873e673")[1]!).drop 1) transfer.id.d
-- a key whose name the public key cannot hold signs nothing
def longName : String := String.ofList (List.replicate (maxSignerLen + 1) 'k')
#guard !(Signature.sign longName transfer.id.d).verify (pubkeyOf longName) transfer.id.d

/-- Two ids with the same 32-bit text. -/
def idA : Digest := ⟨Tag.operation, "c202881"⟩
def idB : Digest := ⟨Tag.operation, "c874990"⟩
def linking (d : Digest) : Genesis :=
  { genesis with globals := genesis.globals.insert gsLinkedFromContract [⟨.contractId d⟩] }

-- a value holding an id commits to the whole id, not to its text
#guard idA.short == idB.short && idA != idB
#guard encode (StrictValue.contractId idA) != encode (StrictValue.contractId idB)
#guard (linking idA).id != (linking idB).id

-- the genesis id commits to the seal closing strategy, after the chain net (`BaseCommitment`)
#guard (genesis.id.d.data.splitOn (encode genesis.chainNet ++ encode genesis.sealClosingStrategy ++
  metadataCommit genesis.metadata)).length == 2

end Rgb.Examples.Ops
