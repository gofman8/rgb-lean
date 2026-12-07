import Rgb.Bitcoin.Chain

/-!
# PSBTs

A BIP-174 PSBT as the wallet builds, signs and reads it: its unsigned transaction and one map
per input, holding the output the input spends (`witness_utxo`) and its transaction
(`non_witness_utxo`), the key origin, the signatures given for it and, once finalized, its
final witness. Extraction puts the final witnesses into the transaction, refusing an absurd fee
rate (`extract_tx`). Output maps are not kept: no rule reads them.
-/

namespace Rgb

/-- BIP-32 origin of a wallet key (`bip32_derivation`, or `tap_key_origins` with
`tap_internal_key`): the master fingerprint, the path's purpose, the keychain the wallet's
scripts are named by, and the index. -/
structure KeyOrigin where
  fingerprint : String
  purpose : Nat
  keychain : String
  index : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An input map of a PSBT. -/
structure PsbtInput where
  /-- The output the input spends (`witness_utxo`). -/
  witnessUtxo : Option TxOut := none
  /-- The transaction the input spends (`non_witness_utxo`). -/
  nonWitnessUtxo : Option Tx := none
  /-- `PSBT_IN_SIGHASH_TYPE`. -/
  sighashType : Option Nat := none
  origin : Option KeyOrigin := none
  /-- ECDSA signatures (`partial_sigs`). -/
  partialSigs : List TxSig := []
  /-- Taproot key-path signature (`tap_key_sig`). -/
  tapKeySig : Option TxSig := none
  /-- Taproot script-path signatures (`tap_script_sigs`). -/
  tapScriptSigs : List TxSig := []
  /-- `final_script_witness`. -/
  finalWitness : Option TxSig := none
  deriving DecidableEq, Repr, Inhabited

/-- A PSBT: its unsigned transaction and one map per input. -/
structure Psbt where
  tx : Tx
  inputs : List PsbtInput
  deriving DecidableEq, Repr, Inhabited

/-- The id of the PSBT's unsigned transaction. -/
def Psbt.txid (p : Psbt) : Txid := p.tx.txid

/-- A PSBT of an unsigned transaction made outside a wallet: each input with the output it spends
on chain `c`. -/
def Psbt.ofTx (c : Chain) (tx : Tx) : Psbt :=
  { tx, inputs := tx.inputs.map fun i => { witnessUtxo := c.output? i.prevout } }

/-- What a PSBT parses into: an unsigned transaction without witnesses, one map per input. -/
def Psbt.wellFormed (p : Psbt) : Bool :=
  p.tx.witness.isEmpty && p.inputs.length == p.tx.inputs.length

/-- The output `o` of the input's previous transaction, which must have `o`'s txid
(`validated_non_witness_prevout`). -/
def PsbtInput.validatedPrevout? (i : PsbtInput) (o : Outpoint) : Option TxOut := do
  let t ← i.nonWitnessUtxo
  if t.txid != o.txid then none else t.outputAt? o.vout

/-- The output input `k` spends (`get_utxo_for`): the witness UTXO, which a non-witness UTXO
present must confirm, else the non-witness UTXO's output. -/
def Psbt.utxoFor? (p : Psbt) (k : Nat) : Option TxOut := do
  let i ← p.inputs[k]?
  let o := (← p.tx.inputs[k]?).prevout
  match i.witnessUtxo, i.nonWitnessUtxo with
  | some w, some _ => if i.validatedPrevout? o == some w then some w else none
  | none, some _ => i.validatedPrevout? o
  | some w, none => some w
  | none, none => none

/-- Why `extract_tx` refuses a PSBT (`ExtractTxError`). -/
inductive ExtractTxError where
  /-- The fee rate, in sat/kwu, is above `maxExtractFeeRate`. -/
  | absurdFeeRate (rate : Nat)
  | missingInputValue
  | sendingTooMuch
  /-- A non-witness UTXO without the spent output: rust-bitcoin panics (`unreachable!`). -/
  | utxoOutOfBounds
  deriving DecidableEq, Repr

def ExtractTxError.message : ExtractTxError → String
  | .absurdFeeRate n => s!"An absurdly high fee rate of {n}"
  | .missingInputValue =>
    "One of the inputs lacked value information (witness_utxo or non_witness_utxo)"
  | .sendingTooMuch =>
    "Transaction would be invalid due to output value being greater than input value."
  | .utxoOutOfBounds => "internal error: entered unreachable code"

/-- `Psbt::DEFAULT_MAX_FEE_RATE`, 25 000 sat/vB, in sat/kwu. -/
def maxExtractFeeRate : Nat := 6250000

/-- `extract_tx`: the fee from each input's witness UTXO, else its non-witness UTXO's output
(no txid check), sums past `u64` giving the largest rate; outputs above the inputs refused; a
fee rate (the transaction's weight is four times the model's size) above `maxExtractFeeRate`
refused; then the transaction with each input's final witness. -/
def Psbt.extractTx (p : Psbt) : Except ExtractTxError Tx := do
  let u64max := 18446744073709551615
  let mut inputs := 0
  for (pin, i) in p.inputs.zip p.tx.inputs do
    let u ← match pin.witnessUtxo, pin.nonWitnessUtxo with
      | some u, _ => pure u
      | none, some t => (t.outputAt? i.prevout.vout).elim (throw .utxoOutOfBounds) pure
      | none, none => throw .missingInputValue
    inputs := inputs + u.value.toNat
    if inputs > u64max then throw (.absurdFeeRate u64max)
  if p.tx.totalOut > u64max then throw (.absurdFeeRate u64max)
  if p.tx.totalOut > inputs then throw .sendingTooMuch
  let rate := min ((inputs - p.tx.totalOut) * 1000) u64max / (4 * p.tx.vsize)
  if rate > maxExtractFeeRate then throw (.absurdFeeRate rate)
  return p.tx.withWitness (p.inputs.map (·.finalWitness))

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
