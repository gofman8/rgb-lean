import Rgb.Bitcoin.Chain

/-!
# PSBTs

A PSBT as the wallet reads it: its unsigned transaction and one map per input, holding the output
the input spends (`witness_utxo`) and the signatures given for it.
-/

namespace Rgb

/-- An input map of a PSBT, as far as the wallet reads it. -/
structure PsbtInput where
  /-- The output the input spends (`witness_utxo`); none in a non-segwit PSBT. -/
  witnessUtxo : Option TxOut := none
  /-- ECDSA signatures (`partial_sigs`). -/
  partialSigs : List TxSig := []
  /-- Taproot script-path signatures (`tap_script_sigs`). -/
  tapScriptSigs : List TxSig := []
  deriving DecidableEq, Repr, Inhabited

/-- A PSBT: its unsigned transaction and one map per input. -/
structure Psbt where
  tx : Tx
  inputs : List PsbtInput
  deriving DecidableEq, Repr, Inhabited

/-- The PSBT a wallet builds for an unsigned transaction: each input with the output it spends. -/
def Psbt.ofTx (c : Chain) (tx : Tx) : Psbt :=
  { tx, inputs := tx.inputs.map fun i => { witnessUtxo := c.output? i.prevout } }

/-- The human-readable part of the network's segwit addresses (`KnownHrp`). -/
def BitcoinNetwork.hrp : BitcoinNetwork → String
  | .mainnet => "bc"
  | .regtest => "bcrt"
  | _ => "tb"

/-- Address text of an output script on `network` (symbolic): none for `OP_RETURN`; a segwit
output is the network's prefix, its kind and a payload (the key's name, or the hex of the
taproot key digest's tag and data); an external address is its own text. -/
def Script.address? (network : BitcoinNetwork) : Script → Option String
  | .p2wpkh k => some s!"{network.hrp}:wpkh:{k}"
  | .p2tr k => some s!"{network.hrp}:tr:{Hex.ofBytes (Bytes.ofString (k.tag ++ "|" ++ k.data))}"
  | .opReturn _ => none
  | .other s => some s

/-- Hex of an output script (symbolic: the hex of its encoding). -/
def Script.hex (s : Script) : String := Hex.ofBytes (encode s).toUTF8.toList

end Rgb
