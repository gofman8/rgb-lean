import Rgb.Ops.Builder
import Rgb.Examples.Validation

/-!
# Builder scenarios (`ContractBuilder`, `TransitionBuilder`)
-/

namespace Rgb.Examples.BuilderScenario

open Rgb Rgb.Schemas Rgb.Examples.NiaValidation

/-- Whether a builder call returned, failed or panicked. -/
def outcome {α : Type} (r : Built α) : Built Unit := r.map fun _ => ()

/-! ## The crate's tests -/

/-- A schema with a fungible type 1 and a declarative type 2. -/
def dumbSchema : Schema :=
  { name := "", genesis := {}
    ownedTypes := OrdMap.ofList
      [(⟨1⟩, ⟨.fungible .unsigned64Bit, "", ⟨0⟩⟩), (⟨2⟩, ⟨.declarative, "", ⟨0⟩⟩)] }
def dumb : TransitionBuilder := TransitionBuilder.ofType default dumbSchema ⟨0⟩
def op1 : OpId := ⟨Digest.of "op" ["1"]⟩
def sealAt (vout : UInt32) : BuilderSeal GraphSeal := .revealed (GraphSeal.witnessVout vout 0)

/-- `dumb` with 65 534 inputs of type 1, numbered from 0. -/
def nearlyFull : TransitionBuilder :=
  { dumb with
    inputs := ⟨(List.range (Bound.u16 - 1)).map fun i => (⟨op1, ⟨1⟩, i.toUInt16⟩, .amount 1)⟩ }
def full : TransitionBuilder := (nearlyFull.addInput ⟨op1, ⟨1⟩, 65534⟩ (.amount 1)).toOption.get!
-- 65 535 inputs complete
#guard ((full.addFungibleStateRaw ⟨1⟩ (sealAt 0) 1).bind (·.completeTransition)).map
  (·.inputs.size) == .ok 65535
-- the next input is refused, and so is one already there
#guard outcome (full.addInput ⟨op1, ⟨2⟩, 0⟩ .void) == .error (.error (.confinement 65536 65535))
#guard outcome (full.addInput ⟨op1, ⟨1⟩, 0⟩ (.amount 1))
  == .error (.error (.confinement 65536 65535))

/-- Fungible state on seals 1, 0, 1 and rights twice on seal 0. -/
def repeated : Built Transition := do
  let t ← dumb.addInput ⟨op1, ⟨1⟩, 0⟩ (.amount 6)
  let t ← t.addFungibleStateRaw ⟨1⟩ (sealAt 1) 1
  let t ← t.addFungibleStateRaw ⟨1⟩ (sealAt 0) 2
  let t ← t.addFungibleStateRaw ⟨1⟩ (sealAt 1) 3
  let t ← t.addRightsRaw ⟨2⟩ (sealAt 0)
  let t ← t.addRightsRaw ⟨2⟩ (sealAt 0)
  t.completeTransition
-- sorted by seal, repeated seals kept in the order they were added
#guard (repeated.map fun t => (t.assignments.find? ⟨1⟩).map fun a => (a.seals, a.amounts))
  == .ok (some ([sealAt 0, sealAt 1, sealAt 1], [2, 1, 3]))
#guard (repeated.map fun t => (t.assignments.find? ⟨2⟩).map (·.len)) == .ok (some 2)
-- by seal alone: on one seal a larger amount added first stays first
#guard ((do
    let t ← dumb.addInput ⟨op1, ⟨1⟩, 0⟩ (.amount 6)
    let t ← t.addFungibleStateRaw ⟨1⟩ (sealAt 1) 3
    let t ← t.addFungibleStateRaw ⟨1⟩ (sealAt 1) 1
    t.completeTransition : Built Transition).map fun t =>
      (t.assignments.find? ⟨1⟩).map (·.amounts)) == .ok (some [3, 1])

/-! ## Issuing the NIA contract of the validation scenarios -/

def niaBuilder : ContractBuilder := ContractBuilder.of {} niaRules .bitcoinRegtest
def genesisSeal : BuilderSeal GenesisSeal := .revealed ⟨utxoA.txid, utxoA.vout, 1⟩

def issue (issued assigned : UInt64) : Built ValidConsignment := do
  let c ← niaBuilder.addGlobalState "spec" (.assetSpec spec)
  let c ← c.addGlobalState "terms" (.contractTerms terms)
  let c ← c.addGlobalState "issuedSupply" (.amount issued)
  let c ← c.addFungibleState "assetOwner" genesisSeal assigned
  c.issueContractRaw 1713261744

-- the builder makes the hand-built genesis
#guard ((issue 1000 1000).map (·.consignment.genesis)) == .ok genesis
-- the genesis is validated: an issued supply the assignments miss is a contract inconsistency
#guard outcome (issue 1000 999) == .error (.error (.contractInconsistency
  (.invalidConsignment (.scriptFailure (mkGenesis 1000 999).id (some 1)))))

/-! ## Refusals, in the builder's order -/

-- owned state of a kind the schema does not give the type
#guard outcome (niaBuilder.addRights "assetOwner" genesisSeal)
  == .error (.error (.invalidStateType osAsset))
#guard outcome (niaBuilder.addData "assetOwner" genesisSeal (.amount 1))
  == .error (.error (.invalidStateType osAsset))
#guard outcome ((ContractBuilder.of {} ifaRules .bitcoinRegtest).addFungibleState "linkRight"
  genesisSeal 1) == .error (.error (.invalidStateType osLink))
-- a global value of another type, or out of its type's bounds (a control character)
#guard outcome (niaBuilder.addGlobalState "spec" (.amount 1)) == .error (.error (.reify .assetSpec))
#guard outcome (niaBuilder.addGlobalState "spec" (.assetSpec { spec with name := ⟨"Te\tther"⟩ }))
  == .error (.error (.reify .assetSpec))
-- terms whose strict encoding passes 65 535 bytes are not serialized; a global by name is looked
-- up first, `add_data` serializes first
def bigTerms : StrictValue := .contractTerms ⟨⟨String.ofList (List.replicate Bound.u16 'a')⟩, none⟩
#guard outcome (niaBuilder.addGlobalState "terms" bigTerms) == .error (.error .strictEncode)
#guard outcome (niaBuilder.addData "nope" genesisSeal bigTerms) == .error (.error .strictEncode)
#guard outcome (niaBuilder.addGlobalState "nope" bigTerms)
  == .error (.panic "cannot find global with the given name")
#guard outcome (niaBuilder.addMetadataRaw ⟨1⟩ bigTerms) == .error (.error .strictEncode)
-- a metadata type set twice, or of another type
def ifaInflate : TransitionBuilder := TransitionBuilder.ofType cid ifa tsInflation
#guard outcome ((ifaInflate.addMetadata "allowedInflation" (.amount 5)).bind
  (·.addMetadata "allowedInflation" (.amount 6)))
  == .error (.error (.metadataInvalid (.alreadyExists msAllowedInflation)))
#guard outcome (ifaInflate.addMetadata "allowedInflation" (.precision .indivisible))
  == .error (.error (.reify .amount))
/-- A schema with 256 metadata types and a builder holding 255 of them. -/
def manyMeta : Schema :=
  { name := "", genesis := {}
    metaTypes := ⟨(List.range 256).map fun i => (⟨i.toUInt16⟩, ⟨.amount, s!"m{i}"⟩)⟩ }
def metaFull : TransitionBuilder :=
  { TransitionBuilder.ofType cid manyMeta ⟨0⟩ with
    builder := { schema := manyMeta
                 metadata := ⟨(List.range 255).map fun i => (⟨i.toUInt16⟩, ⟨.amount 1⟩)⟩ } }
#guard outcome (metaFull.addMetadata "m255" (.amount 1))
  == .error (.error (.metadataInvalid .tooManyValues))
#guard outcome (metaFull.addMetadata "m3" (.amount 1))
  == .error (.error (.metadataInvalid (.alreadyExists ⟨3⟩)))
-- 65 535 values of a global type; 255 owned types
def globalsFull : ContractBuilder :=
  { niaBuilder with builder := { niaBuilder.builder with
      globals := OrdMap.ofList [(gsIssuedSupply, List.replicate Bound.u16 ⟨.amount 1⟩)] } }
#guard outcome (globalsFull.addGlobalState "issuedSupply" (.amount 1))
  == .error (.error (.confinement 65536 65535))
def manyRights : Schema :=
  { name := "", genesis := {}
    ownedTypes := ⟨(List.range 256).map fun i => (⟨i.toUInt16⟩, ⟨.declarative, s!"r{i}", ⟨0⟩⟩)⟩ }
def rightsFull : TransitionBuilder :=
  { TransitionBuilder.ofType cid manyRights ⟨0⟩ with
    builder := { schema := manyRights
                 rights := ⟨(List.range 255).map fun i => (⟨i.toUInt16⟩, [sealAt 0])⟩ } }
#guard outcome (rightsFull.addRights "r255" (sealAt 0)) == .error (.error (.confinement 256 255))
#guard outcome (rightsFull.addRights "r0" (sealAt 0)) == .ok ()
-- names and type numbers the schema lacks panic
#guard outcome (niaBuilder.addGlobalState "nope" (.amount 1))
  == .error (.panic "cannot find global with the given name")
#guard outcome (niaBuilder.addRights "nope" genesisSeal)
  == .error (.panic "cannot find assignment with the given name")
#guard outcome (niaBuilder.addMetadata "nope" (.amount 1))
  == .error (.panic "cannot find meta with the given name")
#guard outcome (TransitionBuilder.named cid nia "nope")
  == .error (.panic "cannot find transition with the given name")
#guard outcome (niaBuilder.addGlobalStateRaw ⟨1⟩ (.amount 1)) == .error
  (.panic "schema should support the global state type: must be checked by the constructor")
#guard outcome (niaBuilder.addMetadataRaw ⟨1⟩ (.amount 1))
  == .error (.panic "schema should support the meta type: must be checked by the constructor")
#guard outcome (niaBuilder.addFungibleStateRaw ⟨1⟩ genesisSeal 1) == .error
  (.panic "schema should support the assignment type: must be checked by the constructor")
-- a transition without inputs panics on completion
#guard outcome dumb.completeTransition == .error
  (.panic "collection size mismatch, use try_from instead: Undersize { len: 0, min_len: 1 }")
-- the Display texts of builder errors
#guard [BuilderError.confinement 65536 65535, .invalidStateType ⟨4000⟩,
    .metadataInvalid (.alreadyExists ⟨3⟩), .strictEncode].map (·.message)
  == ["operation results in collection size 65536 exceeding 65535, which is prohibited",
    "state `4000` provided to the builder has invalid type.",
    "value of metadata type #0x0003 is already set.", "invalid input parameter"]
-- `add_data` runs no strict-types check: a UDA allocation of another type passes
#guard outcome ((TransitionBuilder.ofType cid uda tsTransfer).addData "assetOwner" (sealAt 0)
  (.amount 5)) == .ok ()

/-! ## Transitions -/

-- the nonce is the largest until set
#guard dumb.nonce == 0xFFFFFFFFFFFFFFFF && !dumb.hasInputs
#guard (((dumb.setNonce 7).addInput ⟨op1, ⟨1⟩, 0⟩ (.amount 1)).bind (·.completeTransition)).map
  (·.nonce) == .ok 7

/-- The transfer of the validation scenarios, through the builder. -/
def transfer : Built Transition := do
  let t ← TransitionBuilder.named cid nia "transfer"
  let t ← t.addInput spendGenesis (.amount 1000)
  let t ← t.addFungibleState "assetOwner" (.concealed bobSeal.conceal) 600
  let t ← t.addFungibleState "assetOwner" (.revealed changeSeal) 400
  t.completeTransition
-- the revealed change seal goes before the concealed one; the rest is the hand-built transfer
#guard transfer.map (fun t => (t.assignments.find? osAsset).map (·.amounts))
  == .ok (some [400, 600])
#guard transfer.map (fun t => { t with assignments := t1.assignments }) == .ok t1

/-! ## The stock entry points -/

def niaStock : Stock := { schemas := [niaRules], geneses := [genesis] }
#guard outcome (({} : Stock).contractBuilder {} nia.schemaId .bitcoinRegtest)
  == .error (.stock (.inconsistency (.schemaAbsent nia.schemaId)))
#guard outcome (niaStock.contractBuilder {} nia.schemaId .bitcoinRegtest) == .ok ()
#guard (niaStock.transitionBuilder cid "transfer").map (·.transitionType) == .ok tsTransfer
#guard outcome (({ schemas := [niaRules] } : Stock).transitionBuilder cid "transfer")
  == .error (.stock (.inconsistency (.contractAbsent cid)))
#guard outcome (niaStock.transitionBuilder cid "inflate")
  == .error (.panic "cannot find transition with the given name")
#guard (niaStock.transitionBuilderRaw cid tsInflation).map (·.transitionType) == .ok tsInflation

end Rgb.Examples.BuilderScenario
