import Rgb.Examples.Wallet

/-!
# Signing scenarios

The PSBT of Alice's create-UTXOs begin: its inputs' UTXOs and key origins, extraction and its
refusals, `sign_psbt` with its options and BDK's errors, a segwit v0 wallet's ECDSA signature,
and `finalize_psbt`.
-/

namespace Rgb.Examples.SigningScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario

/-- The PSBT of Alice's create-UTXOs begin. -/
def p0 : Psbt := pendingUtxos.1.psbtOf pendingUtxos.2
def alice : Wallet := pendingUtxos.1
def txid0 : Txid := p0.tx.txid
def sig0 : TxSig := ⟨fundScript, txid0⟩

-- each input spends an output of Alice's vanilla keychain, with its transaction and key origin
#guard p0.inputs.map (·.origin.map (·.keychain)) == [some "vanilla"]
#guard p0.inputs.map (·.witnessUtxo) == [some ⟨100000, fundScript⟩]
#guard p0.utxoFor? 0 == some ⟨100000, fundScript⟩
#guard p0.wellFormed
-- unsigned, it extracts to its transaction without witnesses
#guard p0.extractTx == .ok p0.tx

/-! ## Extraction -/

/-- `p0` with its input map replaced by `i`. -/
def withInput (i : PsbtInput) : Psbt := { p0 with inputs := [i] }
/-- `p0` with `f` applied to its input map. -/
def mapInput (f : PsbtInput → PsbtInput) : Psbt := { p0 with inputs := p0.inputs.map f }
#guard (withInput {}).extractTx == .error .missingInputValue
#guard (withInput { witnessUtxo := some ⟨1, fundScript⟩ }).extractTx == .error .sendingTooMuch
-- the fee reads a non-witness UTXO's output without checking its txid
/-- A transaction other than the one `p0` spends, paying the same output. -/
def otherFunding : Tx := { inputs := [], outputs := [⟨100000, fundScript⟩], lockTime := 7 }
#guard (withInput { nonWitnessUtxo := some otherFunding }).extractTx == .ok p0.tx
#guard (withInput { nonWitnessUtxo := some { inputs := [], outputs := [] } }).extractTx ==
  .error .utxoOutOfBounds
-- the fee of a witness UTXO claiming 10 000 000 sats is above 25 000 sat/vB
#guard (withInput { witnessUtxo := some ⟨10000000, fundScript⟩ }).extractTx ==
  .error (.absurdFeeRate 7569057)
#guard extractSigned (withInput { witnessUtxo := some ⟨10000000, fundScript⟩ }) ==
  .error (.internal "Error from bdk extracting TX: An absurdly high fee rate of 7569057")
#guard extractSigned (withInput { nonWitnessUtxo := some { inputs := [], outputs := [] } }) ==
  .error (.internal "internal error: entered unreachable code")

/-! ## sign_psbt -/

/-- Alice's signature on `p0`'s input. -/
def signed0 : Psbt := (alice.signPsbt (.ok p0)).toOption.get!
-- signed and finalized with the default options, given or not: the final witness is the
-- signature of the key of the spent script
#guard signed0.inputs.map (·.finalWitness) == [some sig0]
#guard alice.signPsbt (.ok p0) {} == .ok signed0
#guard signed0.extractTx.map (·.witness) == .ok [some sig0]
#guard signed0.extractTx.map (·.fullySigned) == .ok true
#guard signed0.extractTx.map (·.txid) == .ok txid0
-- text that is not a PSBT
#guard alice.signPsbt (.error psbtParseError) == .error (.invalidPsbt psbtParseError)
#guard alice.signPsbt (.ok { p0 with inputs := [] }) == .error (.invalidPsbt psbtDataError)
#guard alice.signPsbt (.ok { p0 with tx := { p0.tx with witness := [some sig0] } }) ==
  .error (.invalidPsbt psbtDataError)
/-- Alice, watch-only. -/
def aliceWatch : Wallet := { alice with keys := { alice.keys with mnemonic := none } }
-- a watch-only wallet signs nothing and cannot finalize
#guard (aliceWatch.signPsbt (.ok p0)).map (·.inputs.map (·.finalWitness)) == .ok [none]
#guard (aliceWatch.signPsbt (.ok p0)).map (·.inputs.map (·.tapKeySig)) == .ok [none]
-- without finalizing, the key-path signature; without the internal key, none
#guard (alice.signPsbt (.ok p0) { tryFinalize := false }).map
  (·.inputs.map fun i => (i.tapKeySig, i.finalWitness)) == .ok [(some sig0, none)]
#guard (alice.signPsbt (.ok p0) { signWithTapInternalKey := false }).map
  (·.inputs.map (·.finalWitness)) == .ok [none]
-- without non-witness UTXOs, a taproot input BDK holds the transaction of is verified
/-- `p0` without its non-witness UTXO. -/
def bareP0 : Psbt := mapInput fun i => { i with nonWitnessUtxo := none }
#guard (alice.signPsbt (.ok bareP0)).map (·.inputs.map (·.finalWitness)) == .ok [some sig0]
-- offline Alice holds no transaction yet: the non-witness UTXO is needed
#guard alice1.signPsbt (.ok bareP0) ==
  .error (.internal "Error from bdk signing: Missing non-witness UTXO")
#guard (alice1.signPsbt (.ok bareP0) { trustWitnessUtxo := true }).map
  (·.inputs.map (·.finalWitness)) == .ok [some sig0]
#guard alice1.signPsbt (.ok (mapInput fun i => { i with nonWitnessUtxo := some otherFunding })) ==
  .error (.internal "Error from bdk signing: Invalid non-witness UTXO")
-- sighash types other than the default and ALL need `allowAllSighashes`
/-- `p0` asking for sighash type `n`. -/
def withSighash (n : Nat) : Psbt := mapInput fun i => { i with sighashType := some n }
#guard alice.signPsbt (.ok (withSighash 2)) ==
  .error (.internal "Error from bdk signing: The psbt contains a non standard sighash")
#guard (alice.signPsbt (.ok (withSighash 1))).map (·.inputs.map (·.finalWitness)) ==
  .ok [some sig0]
#guard (alice.signPsbt (.ok (withSighash 2)) { allowAllSighashes := true }).map
  (·.inputs.map (·.finalWitness)) == .ok [some sig0]
#guard alice.signPsbt (.ok (withSighash 4)) { allowAllSighashes := true } ==
  .error (.internal "Error from bdk signing: Invalid SIGHASH for the signing context in use")
-- the key-path sighash needs every input's UTXO
/-- `p0` without UTXOs. -/
def noUtxos : Psbt := mapInput fun i => { i with witnessUtxo := none, nonWitnessUtxo := none }
#guard alice.signPsbt (.ok noUtxos) { trustWitnessUtxo := true } ==
  .error (.internal "Error from bdk signing: Missing witness UTXO")

/-! ## A segwit v0 wallet -/

/-- Carol's segwit v0 wallet, funded and online, and the PSBT of its create-UTXOs begin. -/
def carol0 : Wallet := (Wallet.create dataOf (.fromKeys (generateKeys .regtest .segwitV0
  (Digest.of "scenario/entropy" ["carol"]).fingerprint.toNat))).toOption.get!
def carolAddr : String × Wallet := carol0.getAddress 1700000000
def carolScript : Script := scriptOf carolAddr.1
def carolWorld : World :=
  { chain := (({} : Chain).fund carolScript 100000 0).1, now := 1700000000 }
def carolOnline : Wallet × Online × Result Unit := carolAddr.2.goOnline carolWorld
def carolBegun : Wallet × Tx :=
  (carolOnline.1.createUtxosBegin carolWorld carolOnline.2.1 false (feeRate := 1)).toOption.get!
def carol : Wallet := carolBegun.1
def carolP : Psbt := carol.psbtOf carolBegun.2
def carolSig : TxSig := ⟨carolScript, carolP.tx.txid⟩
#guard carolScript matches .p2wpkh _
-- the ECDSA signature of the spent script's key, then final
#guard (carol.signPsbt (.ok carolP) { tryFinalize := false }).map (·.inputs.map (·.partialSigs)) ==
  .ok [[carolSig]]
#guard (carol.signPsbt (.ok carolP)).map (·.inputs.map (·.finalWitness)) == .ok [some carolSig]
-- no taproot input: the non-witness UTXO is needed
#guard carol.signPsbt (.ok { carolP with inputs := carolP.inputs.map fun i =>
    { i with nonWitnessUtxo := none } }) ==
  .error (.internal "Error from bdk signing: Missing non-witness UTXO")
-- the default sighash type is ALL for ECDSA only: the signer refuses it
#guard carol.signPsbt (.ok { carolP with inputs := carolP.inputs.map fun i =>
    { i with sighashType := some 0 } }) ==
  .error (.internal "Error from bdk signing: The psbt contains a non standard sighash")

/-! ## finalize_psbt -/

/-- Alice's signature, not finalized. -/
def unfinalized : Psbt := (alice.signPsbt (.ok p0) { tryFinalize := false }).toOption.get!
#guard alice.finalizePsbt (.ok unfinalized) == .ok signed0
#guard aliceWatch.finalizePsbt (.ok unfinalized) == .ok signed0
#guard alice.finalizePsbt (.ok signed0) == .ok signed0
#guard alice.finalizePsbt (.error psbtParseError) == .error (.invalidPsbt psbtParseError)
-- an unsigned PSBT, by its wallet or another one
#guard alice.finalizePsbt (.ok p0) == .error .cannotFinalizePsbt
/-- Bob, another wallet. -/
def bob : Wallet := (Wallet.create dataOf (keysOf "bob")).toOption.get!
#guard bob.finalizePsbt (.ok p0) == .error .cannotFinalizePsbt
#guard bob.finalizePsbt (.ok unfinalized) == .error .cannotFinalizePsbt
-- Bob signs nothing of Alice's
#guard (bob.signPsbt (.ok p0) { trustWitnessUtxo := true }).map
  (·.inputs.map (·.tapKeySig)) == .ok [none]

end Rgb.Examples.SigningScenario
