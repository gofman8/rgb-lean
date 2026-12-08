import Rgb.Examples.Mint
import Rgb.Examples.Vanilla

/-!
# Signing scenarios

The PSBT of Alice's create-UTXOs begin: its inputs' UTXOs and the keys of its inputs and
outputs, extraction and its refusals, `sign_psbt` with its options and BDK's errors, the sighash
type and message of each signature, the key a signer derives, script paths, a segwit v0 wallet's
ECDSA signature, and `finalize_psbt`. Every end takes the signed PSBT: online first, then the
PSBT read; the signed transaction extracted; unsigned, or signed over another amount, its inputs
fail the node's script checks.
-/

namespace Rgb.Examples.SigningScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario

/-- The PSBT of Alice's create-UTXOs begin. -/
def p0 : Psbt := pendingUtxos.2
def alice : Wallet := pendingUtxos.1
def txid0 : Txid := p0.tx.txid
/-- Alice's key-path signature of `p0`'s input under sighash type `ty`: over BIP 341's message,
with the output the input spends. -/
def tapSig (ty : Nat) : TxSig :=
  { script := fundScript, ty
    msg := (p0.tx.sighashTaproot 0 [some ⟨100000, fundScript⟩] ty none).getD default }
/-- Under the default sighash type. -/
def sig0 : TxSig := tapSig 0

-- each input spends an output of Alice's vanilla keychain, with its transaction and its key, the
-- internal one, with its origin
#guard p0.inputs.map (·.tapKeyOrigins.toList.map fun (k, ls, o) => (k, ls, o.keychain)) ==
  [[(fundScript, [], "vanilla")]]
#guard p0.inputs.map (·.tapInternalKey) == [some fundScript]
#guard p0.inputs.map (·.bip32Derivation.isEmpty) == [true]
-- each output gets the keys of its script: five colored UTXOs and the vanilla change of Alice's
#guard p0.outputs.map (·.tapKeyOrigins.toList.map fun (k, ls, o) => (k, ls, o.keychain, o.index))
  == ((List.range 5).map fun i => [(alice.coloredScript i, [], "colored", i)]) ++
    [[(alice.vanillaScript 1, [], "vanilla", 1)]]
#guard p0.outputs.map (·.tapInternalKey) == p0.tx.outputs.map (some ·.script)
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
-- every input final, the outputs keep their internal keys and lose their key origins
#guard signed0.outputs == p0.outputs.map ({ · with tapKeyOrigins := {} })
-- signing writes the keys of the wallet's outputs again (`update_psbt_with_descriptor`)
#guard (alice.signPsbt (.ok { p0 with outputs := [] }) { tryFinalize := false }).map (·.outputs)
  == .ok p0.outputs
-- text that is not a PSBT
#guard alice.signPsbt (.error psbtParseError) == .error (.invalidPsbt psbtParseError)
#guard alice.signPsbt (.ok { p0 with inputs := [] }) == .error (.invalidPsbt psbtDataError)
#guard alice.signPsbt (.ok { p0 with outputs := p0.outputs ++ [{}] }) ==
  .error (.invalidPsbt psbtDataError)
#guard alice.signPsbt (.ok { p0 with tx := { p0.tx with witness := [some sig0] } }) ==
  .error (.invalidPsbt psbtDataError)
/-- Alice, watch-only. -/
def aliceWatch : Wallet := { alice with keys := alice.keys.withoutMnemonic }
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
  .ok [some (tapSig 1)]
#guard (alice.signPsbt (.ok (withSighash 2)) { allowAllSighashes := true }).map
  (·.inputs.map (·.finalWitness)) == .ok [some (tapSig 2)]
#guard alice.signPsbt (.ok (withSighash 4)) { allowAllSighashes := true } ==
  .error (.internal "Error from bdk signing: Invalid SIGHASH for the signing context in use")
-- the key-path sighash needs every input's UTXO
/-- `p0` without UTXOs. -/
def noUtxos : Psbt := mapInput fun i => { i with witnessUtxo := none, nonWitnessUtxo := none }
#guard alice.signPsbt (.ok noUtxos) { trustWitnessUtxo := true } ==
  .error (.internal "Error from bdk signing: Missing witness UTXO")
-- with the witness UTXO trusted, the signer's own checks: a non-witness UTXO must validate and
-- agree with the witness UTXO
#guard alice.signPsbt (.ok (mapInput fun i => { i with nonWitnessUtxo := some otherFunding }))
    { trustWitnessUtxo := true } ==
  .error (.internal "Error from bdk signing: Invalid non-witness UTXO")
#guard alice.signPsbt (.ok (mapInput fun i => { i with witnessUtxo := some ⟨1, fundScript⟩ }))
    { trustWitnessUtxo := true } ==
  .error (.internal "Error from bdk signing: Invalid non-witness UTXO")
-- without a non-witness UTXO, the witness UTXOs must all be taproot
#guard alice.signPsbt (.ok (mapInput fun i =>
    { i with nonWitnessUtxo := none, witnessUtxo := some ⟨100000, .p2wpkh "x"⟩ })) ==
  .error (.internal "Error from bdk signing: Missing non-witness UTXO")
-- a signature carries its sighash type and signs BIP 341's message for it, SINGLE's with an
-- output at the input's index
#guard (alice.signPsbt (.ok (withSighash 3)) { allowAllSighashes := true }).map
  (·.inputs.map (·.finalWitness)) == .ok [some (tapSig 3)]
/-- `p0` asking for SINGLE, its transaction without outputs. -/
def singleP : Psbt := { withSighash 3 with tx := { p0.tx with outputs := [] }, outputs := [] }
#guard alice.signPsbt (.ok singleP) { allowAllSighashes := true } == .error (.internal
  "Error from bdk signing: Error while computing the hash to sign a Taproot input: sighash single")
-- combined, a PSBT keeps its own sighash type and takes the other's key fields
#guard ((withSighash 1).combine? (withSighash 2)).map (·.inputs.map (·.sighashType)) ==
  some [some 1]
#guard (({ p0 with outputs := [] } : Psbt).combine? p0).map (·.outputs) == some p0.outputs

/-! ## The key a signer derives -/

-- a signer signs with the first key, ECDSA ones then taproot ones in key order, named at its
-- origin, and the key it derives there must be that one (BDK's `InvalidKey`)
/-- `p0` naming `key` too at the origin of the key its input spends with. -/
def namedAt (key : Script) : Psbt := mapInput fun i =>
  { i with tapKeyOrigins := i.tapKeyOrigins.insert key ([], alice.keyOrigin .internal 0) }
#guard fundScript == alice.vanillaScript 0 && compare (alice.coloredScript 0) fundScript == .lt
#guard alice.signPsbt (.ok (namedAt (alice.coloredScript 0))) ==
  .error (.internal s!"Error from bdk signing: {invalidKeyText}")
-- after the key it derives, another one is not reached
#guard (alice.signPsbt (.ok (namedAt (.other "later")))).map (·.inputs.map (·.finalWitness)) ==
  .ok [some sig0]

/-! ## Script paths -/

/-- A taproot output of a script tree in two of whose leaves Alice's vanilla key 0 signs, as a
cosigner's key does in a multisig output; the leaves' hashes. -/
def treeScript : Script := .p2tr (Digest.of "tree" [])
def leaf1 : Digest := Digest.of Tag.tapLeaf ["1"]
def leaf2 : Digest := Digest.of Tag.tapLeaf ["2"]
/-- `p0` spending `treeScript`, naming Alice's key for the two leaves, with internal key `ik`. -/
def leafP (ik : Option Script := none) : Psbt := mapInput fun i =>
  { i with witnessUtxo := some ⟨100000, treeScript⟩, nonWitnessUtxo := none
           tapInternalKey := ik
           tapKeyOrigins := .ofList [(fundScript, ([leaf1, leaf2], alice.keyOrigin .internal 0))] }
/-- Alice's signature of `leafP`'s input in leaf `l`, on the key path for none. -/
def leafSig (l : Option Digest) : TxSig :=
  { script := fundScript, ty := 0, leaf := l
    msg := (p0.tx.sighashTaproot 0 [some ⟨100000, treeScript⟩] 0 l).getD default }
/-- Alice's script-path signatures of `p`'s input under `opts`, not finalizing. -/
def leafSigs (p : Psbt) (opts : SignOptions := {}) : Result (List (List TxSig)) :=
  (alice.signPsbt (.ok p) { opts with tryFinalize := false }).map (·.inputs.map (·.tapScriptSigs))
-- a signature in each leaf of the key, over the leaf's message; on the key path only when the key
-- is the internal one
#guard leafSigs leafP == .ok [[leafSig (some leaf1), leafSig (some leaf2)]]
#guard (alice.signPsbt (.ok leafP) { tryFinalize := false }).map (·.inputs.map (·.tapKeySig)) ==
  .ok [none]
#guard (alice.signPsbt (.ok (leafP (some fundScript))) { tryFinalize := false }).map
  (·.inputs.map (·.tapKeySig)) == .ok [some (leafSig none)]
-- the leaves the options let it sign in
#guard leafSigs leafP { tapLeavesOptions := .including [leaf2] } == .ok [[leafSig (some leaf2)]]
#guard leafSigs leafP { tapLeavesOptions := .excluding [leaf2] } == .ok [[leafSig (some leaf1)]]
#guard leafSigs leafP { tapLeavesOptions := .none } == .ok [[]]
-- a leaf signed already is not signed again
#guard ((alice.signPsbt (.ok leafP) { tryFinalize := false }).bind (leafSigs ·)) ==
  .ok [[leafSig (some leaf1), leafSig (some leaf2)]]
-- Alice's descriptor is satisfied on the key path only: the input stays unfinalized
#guard (alice.signPsbt (.ok leafP)).map (·.inputs.map (·.finalWitness)) == .ok [none]

/-! ## A segwit v0 wallet -/

/-- Carol's segwit v0 wallet, funded and online, and the PSBT of its create-UTXOs begin. -/
def carol0 : Wallet := (Wallet.create dataOf (.fromKeys (generateKeys .regtest .segwitV0
  (Digest.of "scenario/entropy" ["carol"]).fingerprint.toNat))).toOption.get!
def carolAddr : String × Wallet := carol0.getAddress 1700000000
def carolScript : Script := scriptOf carolAddr.1
def carolWorld : World :=
  { chain := (({} : Chain).fund carolScript 100000 0).1, now := 1700000000 }
def carolOnline : Wallet × Online × Result Unit := carolAddr.2.goOnline carolWorld
def carolBegun : Wallet × Psbt :=
  (carolOnline.1.createUtxosBegin carolWorld carolOnline.2.1 false (feeRate := 1)).toOption.get!
def carol : Wallet := carolBegun.1
def carolP : Psbt := carolBegun.2
/-- Carol's ECDSA signature of her input under ALL: over BIP 143's message, with the output it
spends. -/
def carolSig : TxSig :=
  { script := carolScript, msg := carolP.tx.sighashV0 0 ⟨100000, carolScript⟩ 1, ty := 1 }
#guard carolScript matches .p2wpkh _
-- the ECDSA signature of the spent script's key, then final
#guard (carol.signPsbt (.ok carolP) { tryFinalize := false }).map (·.inputs.map (·.partialSigs)) ==
  .ok [[carolSig]]
#guard (carol.signPsbt (.ok carolP)).map (·.inputs.map (·.finalWitness)) == .ok [some carolSig]
-- each input and output names its ECDSA key with its origin
#guard carolScript == carol.vanillaScript 0
#guard carolP.inputs.map (·.bip32Derivation.toList.map fun (k, o) => (k, o.keychain, o.index)) ==
  [[(carolScript, "vanilla", 0)]]
#guard carolP.outputs.map (·.bip32Derivation.toList.map fun (k, o) => (k, o.keychain, o.index)) ==
  ((List.range 5).map fun i => [(carol.coloredScript i, "colored", i)]) ++
    [[(carol.vanillaScript 1, "vanilla", 1)]]
-- every input final, the outputs lose their key origins, the only key fields they had
#guard (carol.signPsbt (.ok carolP)).map (·.outputs) == .ok []
/-- `carolP` with `f` applied to its input map. -/
def carolInput (f : PsbtInput → PsbtInput) : Psbt := { carolP with inputs := carolP.inputs.map f }
-- an allowed sighash type of its own signs BIP 143's message for it, a standard ECDSA type only
#guard (carol.signPsbt (.ok (carolInput fun i => { i with sighashType := some 0x83 }))
    { allowAllSighashes := true }).map (·.inputs.map (·.finalWitness)) ==
  .ok [some { carolSig with
    ty := 0x83, msg := carolP.tx.sighashV0 0 ⟨100000, carolScript⟩ 0x83 }]
#guard carol.signPsbt (.ok (carolInput fun i => { i with sighashType := some 0 }))
    { allowAllSighashes := true } ==
  .error (.internal "Error from bdk signing: Error computing the sighash: invalid sighash type")
-- the spent output must be known, and not taproot
#guard carol.signPsbt (.ok (carolInput fun i => { i with witnessUtxo := none, nonWitnessUtxo := none
    })) { trustWitnessUtxo := true } == .error (.internal
  "Error from bdk signing: Error computing the sighash: missing spend utxo in PSBT")
#guard carol.signPsbt (.ok (carolInput fun i =>
    { i with witnessUtxo := some ⟨100000, fundScript⟩, nonWitnessUtxo := none }))
    { trustWitnessUtxo := true } == .error (.internal ("Error from bdk signing: Error computing " ++
  "the sighash: attempt to sign an input with the wrong signing algorithm"))
-- the key derived at the origin named first must be the key named
#guard carol.signPsbt (.ok (carolInput fun i =>
    { i with bip32Derivation := i.bip32Derivation.insert (carol.coloredScript 0)
               (carol.keyOrigin .internal 0) })) ==
  .error (.internal s!"Error from bdk signing: {invalidKeyText}")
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
#guard unfinalized.outputs == p0.outputs
-- without UTXOs the finalizer finds the descriptor by the key named at the wallet's origin, which
-- must be the one derived there
/-- `unfinalized` without UTXOs, naming `key` at the origin of the key its input spends with. -/
def keysOnly (key : Script) : Psbt :=
  { unfinalized with inputs := unfinalized.inputs.map fun i =>
      { i with witnessUtxo := none, nonWitnessUtxo := none
               tapKeyOrigins := OrdMap.ofList [(key, ([], alice.keyOrigin .internal 0))] } }
#guard (alice.finalizePsbt (.ok (keysOnly fundScript))).map (·.inputs.map (·.finalWitness)) ==
  .ok [some sig0]
#guard alice.finalizePsbt (.ok (keysOnly (alice.coloredScript 0))) == .error .cannotFinalizePsbt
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
-- the sighash types are checked on every input, also on those no signer of the wallet signs
#guard bob.signPsbt (.ok (withSighash 2)) { trustWitnessUtxo := true } ==
  .error (.internal "Error from bdk signing: The psbt contains a non standard sighash")

/-! ## Ends -/

/-- The node's refusal of an input without its signature, through the Electrum server. -/
def unsignedRefusal (o : Outpoint) : Error :=
  .failedBroadcast s!"Electrum error: {(BroadcastError.scriptVerifyFailed o).reason}"
def coin0 : Outpoint := (p0.tx.inputs.headD default).prevout
-- a watch-only wallet begins, the wallet with the keys signs, the watch-only one ends
def woBegun : Wallet × Psbt :=
  (VanillaScenario.wo.createUtxosBegin world0 onl false (feeRate := 1)).toOption.get!
#guard (woBegun.1.createUtxosEnd world0 onl (alice.signed woBegun.2)).map (·.2.2) == .ok 5
#guard (woBegun.1.createUtxosEnd world0 onl (woBegun.1.signed woBegun.2)).map (·.2.2) ==
  .error (unsignedRefusal coin0)
-- unsigned, or signed and not finalized, the node refuses it and nothing changes; finalized,
-- it ends
#guard (alice.createUtxosEnd world0 onl (.ok p0)).map (·.2.2) == .error (unsignedRefusal coin0)
#guard (alice.createUtxosEnd world0 onl (.ok unfinalized)).map (·.2.2) ==
  .error (unsignedRefusal coin0)
#guard (alice.createUtxosEnd world0 onl (alice.finalizePsbt (.ok unfinalized) |>.mapError reprStr)
  ).map (·.2.2) == .ok 5
-- the node checks each signature's message: under ALL with ANYONECANPAY it ends; over an amount
-- the chain does not have, it refuses it
#guard (alice.createUtxosEnd world0 onl ((alice.signPsbt (.ok (withSighash 0x81))
  { allowAllSighashes := true }).mapError reprStr)).map (·.2.2) == .ok 5
/-- `bareP0` claiming one sat more for its input. -/
def moreP0 : Psbt :=
  { bareP0 with inputs := bareP0.inputs.map fun i =>
      { i with witnessUtxo := some ⟨100001, fundScript⟩ } }
#guard (alice.signPsbt (.ok moreP0)).map (·.inputs.map (·.finalWitness.map (·.msg))) ==
  .ok [p0.tx.sighashTaproot 0 [some ⟨100001, fundScript⟩] 0 none]
#guard (alice.createUtxosEnd world0 onl (alice.signed moreP0)).map (·.2.2) ==
  .error (unsignedRefusal coin0)
-- online first, then the PSBT read
#guard (alice.createUtxosEnd world0 ⟨0⟩ (.error psbtParseError)).map (·.2.2) ==
  .error .cannotChangeOnline
#guard (alice.createUtxosEnd world0 onl (.error psbtDataError)).map (·.2.2) ==
  .error (.invalidPsbt psbtDataError)
#guard (alice.sendBtcEnd world0 onl (.error psbtParseError)).map (·.2.2) ==
  .error (.invalidPsbt psbtParseError)
#guard (alice.drainToEnd world0 onl (.ok { p0 with inputs := [] })).map (·.2.2) ==
  .error (.invalidPsbt psbtDataError)

section
open IfaOperations
-- the RGB ends too
#guard [(a2.burnEnd w1 ⟨0⟩ (.error psbtDataError)).map (·.2.2),
    (a2.inflateEnd w1 ⟨0⟩ (.error psbtDataError)).map (·.2.2),
    (a2.linkEnd w1 ⟨0⟩ (.error psbtDataError)).map (·.2.2),
    (a2.sendEnd w1 ⟨0⟩ (.error psbtDataError)).map (·.2.2),
    (MintScenario.aliceB1.mintEnd MintScenario.wm2 ⟨0⟩ (.error psbtDataError)).2.2] ==
  List.replicate 5 (.error .cannotChangeOnline)
#guard [(a2.burnEnd w1 o (.error psbtDataError)).map (·.2.2),
    (a2.inflateEnd w1 o (.error psbtDataError)).map (·.2.2),
    (a2.linkEnd w1 o (.error psbtDataError)).map (·.2.2),
    (a2.sendEnd w1 o (.error psbtDataError)).map (·.2.2)] ==
  List.replicate 4 (.error (.invalidPsbt psbtDataError))
/-- The burn's PSBT, its input's witness UTXO claiming 10 BTC: the fee rate is absurd. -/
def absurdBurn : Psbt :=
  let p := burnBegun.2.psbt
  { p with inputs := p.inputs.map fun i =>
      { i with witnessUtxo := i.witnessUtxo.map ({ · with value := 1000000000 }) } }
-- the signed transaction is extracted before the operation is looked up: the wallet that began
-- the burn and another one get the same error
def absurdError : Error :=
  .internal "Error from bdk extracting TX: An absurdly high fee rate of 2347415742"
#guard (burnBegun.1.burnEnd w1 o (.ok absurdBurn)).map (·.2.2) == .error absurdError
#guard (a2.burnEnd w1 o (.ok absurdBurn)).map (·.2.2) == .error absurdError
-- a burn's consignment carries its signed transaction
#guard (burnEnded.map fun (w, world, _) => (keptOf w world burnBegun.2.txid).all fun x =>
  x.2.bundles.any fun b => b.witnessId == burnBegun.2.txid && b.tx.fullySigned) == .ok true
end

section
open TransferScenario
-- a donation's consignment carries the signed transaction, a transfer's the unsigned one
#guard (sentOf donEnded).bundles.any (·.tx.fullySigned)
#guard !(sentOf ended).bundles.any (·.tx.fullySigned)
-- a donation is broadcast at its end: unsigned, the node refuses it
#guard (donBegun.1.sendEnd world2 aliceO (.ok donBegun.2.psbt)).map (·.2.2) ==
  .error (unsignedRefusal (donBegun.2.psbt.tx.inputs.headD default).prevout)
-- a transfer's end broadcasts nothing, so its unsigned PSBT ends
#guard (begun.1.sendEnd world2 aliceO (.ok begun.2.psbt)).isOk
-- another wallet's PSBT is unknown to it
#guard (bob1.sendEnd world2 bobO (begun.1.signed begun.2.psbt)).map (·.2.2) ==
  .error (.unknownTransfer (toString begun.2.txid))
-- the all-in-one send needs the keys
#guard (VanillaScenario.wo.send world2 aliceO [(usdt, [toBob])] false 1 1 (world2.now + 3600)).map
  (·.2.2) == .error .watchOnly
end

-- a mint ended with its unsigned PSBT once its lock is final: the node refuses it, the mint
-- stays initiated
#guard (MintScenario.aliceB1.mintEnd MintScenario.bobC3.2.1 MintScenario.aliceMO
  (.ok MintScenario.m1.2.2.psbt)).2.2.map (·.txid) ==
  .error (unsignedRefusal (MintScenario.m1.2.2.psbt.tx.inputs.headD default).prevout)

/-! ## The fee-rate limit of extraction -/

section
open TransferScenario
/-- Alice with a colored and a vanilla UTXO of 1 BTC. -/
def richWorld : World :=
  let c := (world2.chain.fund (alice5.coloredScript 0) 100000000 9).1
  { world2 with chain := (c.fund (alice5.vanillaScript 0) 100000000 10).1 }
def richAlice : Wallet :=
  ((alice5.sync richWorld aliceO ⟨.colored, .fullSync⟩).bind
    (·.sync richWorld aliceO ⟨.vanilla 0, .fullSync⟩)).toOption.get!
/-- Alice's send to Bob at `rate` sat/vB. -/
def richSend (rate : Nat) : Result Txid :=
  (richAlice.sendBegin richWorld aliceO [(usdt, [toBob])] false rate 1 (world2.now + 3600)).map
    (·.2.txid)
-- an RGB begin names its operation by the extracted PSBT: above 25 000 sat/vB it fails there
#guard (richSend 25000).isOk
#guard richSend 25001 ==
  .error (.internal "Error from bdk extracting TX: An absurdly high fee rate of 6250250")
-- a vanilla begin does not extract: its end does
def richBtc : Wallet × Psbt :=
  (richAlice.sendBtcBegin richWorld aliceO payee 1000 25001).toOption.get!
#guard (richBtc.1.sendBtcEnd richWorld aliceO (richBtc.1.signed richBtc.2)).map (·.2.2) ==
  .error (.internal "Error from bdk extracting TX: An absurdly high fee rate of 6250250")
end

/-! ## A multisig input's witness -/

/-- A cosigner named by its fingerprint. -/
def cosigner (fp : String) : Cosigner :=
  { accountXpubVanilla := "", accountXpubColored := "", masterFingerprint := fp }
/-- A 2-of-2 multisig wallet of cosigners `a` and `b`. -/
def msig : Wallet :=
  { alice with keys := .multisig { cosigners := [cosigner "a", cosigner "b"]
                                   thresholdColored := 2, thresholdVanilla := 2 } default }
/-- Its vanilla script 0 and leaf, a coin of it and a transaction spending the coin. -/
def msScript : Script := msig.spk .internal 0
def msLeaf : Digest := Wallet.multisigLeaf msScript
def msSpent : TxOut := ⟨100000, msScript⟩
def msTx : Tx :=
  { inputs := [⟨⟨⟨Digest.of "coin" []⟩, 0⟩, 0xFFFFFFFD⟩], outputs := [⟨99000, .p2wpkh "bob"⟩] }
/-- Cosigner `fp`'s signature in the leaf, over its message with the coin's output `spent`. -/
def msSig (fp : String) (spent : TxOut := msSpent) : TxSig :=
  { script := taprootScript fp "vanilla" 0, ty := 0, leaf := some msLeaf
    msg := (msTx.sighashTaproot 0 [some spent] 0 (some msLeaf)).getD default }
/-- Whether the transaction `msig` finalizes from the signatures `sigs` passes the node's script
check. -/
def msVerifies (sigs : List TxSig) : Bool :=
  let p : Psbt := { tx := msTx, inputs := [{ witnessUtxo := some msSpent, tapScriptSigs := sigs }] }
  ((msig.finalizePsbt (.ok p)).toOption.bind (·.extractTx.toOption)).any
    (·.witnessSatisfies 0 [msSpent])
-- the threshold of cosigner signatures makes the witness, with their message, type and leaf
#guard msVerifies [msSig "a", msSig "b"]
-- one of them, or both, over another amount: the node refuses the witness
#guard !msVerifies [msSig "a", msSig "b" ⟨99999, msScript⟩]
#guard !msVerifies [msSig "a" ⟨99999, msScript⟩, msSig "b" ⟨99999, msScript⟩]

/-- A 2-of-3 multisig wallet of cosigners `c`, `a` and `b`, its vanilla script 0 and leaf. -/
def msig3 : Wallet :=
  { alice with keys := .multisig { cosigners := [cosigner "c", cosigner "a", cosigner "b"]
                                   thresholdColored := 2, thresholdVanilla := 2 } default }
def ms3Script : Script := msig3.spk .internal 0
def ms3Leaf : Digest := Wallet.multisigLeaf ms3Script
def ms3Spent : TxOut := ⟨100000, ms3Script⟩
/-- Cosigner `fp`'s signature in `leaf` under sighash type `ty`, over its message with `spent`. -/
def ms3Sig (fp : String) (spent : TxOut := ms3Spent) (ty : Nat := 0) (leaf : Digest := ms3Leaf) :
    TxSig :=
  { script := taprootScript fp "vanilla" 0, ty, leaf := some leaf
    msg := (msTx.sighashTaproot 0 [some spent] ty (some leaf)).getD default }
/-- `msTx` spending the 2-of-3 coin with the leaf signatures `sigs` and the key-path one `kp`. -/
def ms3P (sigs : List TxSig) (kp : Option TxSig := none) : Psbt :=
  { tx := msTx
    inputs := [{ witnessUtxo := some ms3Spent, tapScriptSigs := sigs, tapKeySig := kp }] }
def ms3Final (p : Psbt) : Option Tx :=
  (msig3.finalizePsbt (.ok p)).toOption.bind (·.extractTx.toOption)
def ms3Verifies (p : Psbt) : Bool := (ms3Final p).any (·.witnessSatisfies 0 [ms3Spent])
-- the witness takes the signatures in reverse `multi_a` order (the keys sorted: `a`, `b`, `c`)
-- up to the threshold: `c`'s and `b`'s, and `a`'s over another amount is left out
#guard ms3Verifies (ms3P [ms3Sig "a" ⟨99999, ms3Script⟩, ms3Sig "b", ms3Sig "c"])
#guard !ms3Verifies (ms3P [ms3Sig "a", ms3Sig "b", ms3Sig "c" ⟨99999, ms3Script⟩])
-- each signature signs under its own sighash type
#guard ms3Verifies (ms3P [ms3Sig "b" (ty := 1), ms3Sig "c"])
-- a signature in another leaf does not count
#guard msig3.finalizePsbt (.ok (ms3P [ms3Sig "a", ms3Sig "b" (leaf := leaf1)])) ==
  .error .cannotFinalizePsbt
-- a key-path signature makes the witness, whoever made it: the node refuses Alice's
#guard (ms3Final (ms3P [ms3Sig "a", ms3Sig "b"] (some sig0))).map (·.witness) == some [some sig0]
#guard !ms3Verifies (ms3P [ms3Sig "a", ms3Sig "b"] (some sig0))
/-- `ms3P`'s input without UTXOs, naming the key `key` in `leaves` at cosigner `b`'s origin of
index 0. -/
def ms3Named (key : Script) (leaves : List Digest := []) : Psbt :=
  let o := Wallet.cosignerOrigin (cosigner "b") .internal 0
  let i : PsbtInput := { tapScriptSigs := [ms3Sig "a", ms3Sig "b"]
                         tapKeyOrigins := OrdMap.ofList [(key, (leaves, o))] }
  { tx := msTx, inputs := [i] }
-- without UTXOs, the descriptor is the one a cosigner key names at its origin, with or without
-- leaves, once the key derived there is that key
#guard (msig3.finalizePsbt (.ok (ms3Named (taprootScript "b" "vanilla" 0)))).map
  (·.inputs.map (·.finalWitness.map (·.script))) == .ok [some ms3Script]
#guard msig3.finalizePsbt (.ok (ms3Named (taprootScript "a" "vanilla" 0) [ms3Leaf])) ==
  .error .cannotFinalizePsbt

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.SigningScenario
