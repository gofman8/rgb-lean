import Rgb.Ops.Psbt

/-!
# Committing bundles to a witness

How a wallet anchors bundles in a transaction (the opret path of
`rgb-psbt-utils`, the only one rgb-lib uses): the bundles of all contracts the
transaction moves go into one MPC tree; its commitment goes into the first
`OP_RETURN` output (one is added at index 0 if there is none); each contract's
anchor is its MPC proof with an opret proof. The result is the fascia the stash
consumes and the witness bundles consignments carry.
-/

namespace Rgb

/-- Commit the transitions of the bundles into `tx` the way rgb-lib colors a PSBT: flag the
opret host, set its entropy, push the transitions, set the opret method, then commit
(`rgb_commit`). -/
def commitBundles (tx : Tx) (bundles : List (ContractId × TransitionBundle)) (entropy : UInt64) :
    Except CommitError Fascia := do
  let (p, _) := ({ tx } : RgbPsbt).setOpretHost
  let host := (p.tx.outputs.findIdx? (·.script.isOpReturn)).getD 0
  let (p, _) ← (p.setMpcEntropy host entropy).mapError (.rgb ∘ .mpc)
  let (p, _) ← (p.pushTransitions (bundles.flatMap fun (_, b) =>
    b.knownTransitions.map (·.transition))).mapError .rgb
  let (_, f) ← (p.setRgbCloseMethod .opretFirst).commit
  return f

/-- The witness bundle of one contract of a fascia. -/
def Fascia.witnessBundle? (f : Fascia) (cid : ContractId) : Option WitnessBundle := do
  let b ← f.bundles.find? cid
  let a ← f.sealWitness.anchor? cid
  return { tx := f.sealWitness.tx, anchor := a, bundle := b }

/-- A transaction spending `inputs` with `outputs` (no commitment yet). -/
def mkTx (inputs : List Outpoint) (outputs : List TxOut) (lockTime : UInt32 := 0) : Tx :=
  { inputs := inputs.map (⟨·, 0xFFFFFFFD⟩), outputs, lockTime }

end Rgb
