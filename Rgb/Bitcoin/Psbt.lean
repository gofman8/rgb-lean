import Rgb.Bitcoin.Chain

/-!
# PSBTs

A BIP-174 PSBT as the wallet builds, signs and reads it: its unsigned transaction, one map per
input, holding the output the input spends (`witness_utxo`) and its transaction
(`non_witness_utxo`), the sighash type, the keys with their origins, the signatures given for it
and, once finalized, its final witness; and one map per output with the keys of its script.
Extraction puts the final witnesses into the transaction, refusing an absurd fee rate
(`extract_tx`).
-/

namespace Rgb

/-- BIP-32 origin of a wallet key (`KeySource`): the master fingerprint, the path's purpose, the
keychain the wallet's scripts are named by, and the index. -/
structure KeyOrigin where
  fingerprint : String
  purpose : Nat
  keychain : String
  index : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The key fields of a PSBT input or output map (BIP 174, BIP 371), each key named by the
single-key script it controls. -/
structure PsbtKeys where
  /-- ECDSA keys and their origins (`bip32_derivation`). -/
  bip32Derivation : OrdMap Script KeyOrigin := {}
  /-- `tap_internal_key`. -/
  tapInternalKey : Option Script := none
  /-- Taproot keys, each with the hashes of the leaves it signs in (none for a key-path key) and
  its origin (`tap_key_origins`). -/
  tapKeyOrigins : OrdMap Script (List Digest × KeyOrigin) := {}
  deriving DecidableEq, Repr, Inhabited

/-- `Output::combine` of the key fields: the entries of both, `b`'s on a common key; the internal
key `a` lacks taken from `b`. -/
def PsbtKeys.combine (a b : PsbtKeys) : PsbtKeys :=
  { bip32Derivation := b.bip32Derivation.toList.foldl (fun m (k, v) => m.insert k v)
      a.bip32Derivation
    tapInternalKey := a.tapInternalKey <|> b.tapInternalKey
    tapKeyOrigins := b.tapKeyOrigins.toList.foldl (fun m (k, v) => m.insert k v) a.tapKeyOrigins }

/-- Output maps without the empty ones at the end, which a PSBT's list leaves out. -/
def PsbtKeys.trim (l : List PsbtKeys) : List PsbtKeys := (l.reverse.dropWhile (· == {})).reverse

/-- The key fields `update_with_descriptor_unchecked` writes over `a`: `b`'s entries, its internal
key if it has one. -/
def PsbtKeys.update (a b : PsbtKeys) : PsbtKeys :=
  { a.combine b with tapInternalKey := b.tapInternalKey <|> a.tapInternalKey }

/-- An input map of a PSBT. -/
structure PsbtInput extends PsbtKeys where
  /-- The output the input spends (`witness_utxo`). -/
  witnessUtxo : Option TxOut := none
  /-- The transaction the input spends (`non_witness_utxo`). -/
  nonWitnessUtxo : Option Tx := none
  /-- `PSBT_IN_SIGHASH_TYPE`. -/
  sighashType : Option Nat := none
  /-- ECDSA signatures (`partial_sigs`), one per key. -/
  partialSigs : List TxSig := []
  /-- Taproot key-path signature (`tap_key_sig`). -/
  tapKeySig : Option TxSig := none
  /-- Taproot script-path signatures (`tap_script_sigs`), one per key and leaf. -/
  tapScriptSigs : List TxSig := []
  /-- `final_script_witness`. -/
  finalWitness : Option TxSig := none
  deriving DecidableEq, Repr, Inhabited

/-- The origins of the input's script-path keys: a multisig input's cosigner keys. -/
def PsbtInput.leafOrigins (i : PsbtInput) : List KeyOrigin :=
  i.tapKeyOrigins.values.filterMap fun (leaves, o) => if leaves.isEmpty then none else some o

/-- `sigs` with `s` in, in place of the signature of its key and leaf (a map's `insert`). -/
def TxSig.insertInto (s : TxSig) (sigs : List TxSig) : List TxSig :=
  sigs.filter (fun x => (x.script, x.leaf) != (s.script, s.leaf)) ++ [s]

/-- A PSBT: its unsigned transaction, one map per input and the key fields of each output's map
(an output past the list holds none). -/
structure Psbt where
  tx : Tx
  inputs : List PsbtInput
  outputs : List PsbtKeys := []
  deriving DecidableEq, Repr, Inhabited

/-- `Input::combine`: the fields `a` lacks taken from `b` (a witness UTXO taken this way drops the
non-witness one), `a`'s sighash type, the signatures and key entries of both (`b`'s on a common
key). -/
def PsbtInput.combine (a b : PsbtInput) : PsbtInput :=
  let nonWitness := a.nonWitnessUtxo <|> b.nonWitnessUtxo
  let (witnessUtxo, nonWitnessUtxo) := match a.witnessUtxo, b.witnessUtxo with
    | none, some u => (some u, none)
    | u, _ => (u, nonWitness)
  { toPsbtKeys := a.toPsbtKeys.combine b.toPsbtKeys, witnessUtxo, nonWitnessUtxo
    sighashType := a.sighashType
    partialSigs := b.partialSigs.foldl (fun l s => s.insertInto l) a.partialSigs
    tapKeySig := a.tapKeySig <|> b.tapKeySig
    tapScriptSigs := b.tapScriptSigs.foldl (fun l s => s.insertInto l) a.tapScriptSigs
    finalWitness := a.finalWitness <|> b.finalWitness }

/-- `Psbt::combine`: PSBTs of the same unsigned transaction, each input and output combined;
another transaction is refused (`UnexpectedUnsignedTx`). -/
def Psbt.combine? (a b : Psbt) : Option Psbt :=
  if a.tx != b.tx then none
  else
    let outputs := (List.range (max a.outputs.length b.outputs.length)).map fun j =>
      (a.outputs.getD j {}).combine (b.outputs.getD j {})
    some { a with inputs := (a.inputs.zip b.inputs).map fun (x, y) => x.combine y
                  outputs := PsbtKeys.trim outputs }

/-- The id of the PSBT's unsigned transaction. -/
def Psbt.txid (p : Psbt) : Txid := p.tx.txid

/-- A PSBT of an unsigned transaction made outside a wallet: each input with the output it spends
on chain `c`. -/
def Psbt.ofTx (c : Chain) (tx : Tx) : Psbt :=
  { tx, inputs := tx.inputs.map fun i => { witnessUtxo := c.output? i.prevout } }

/-- What a PSBT parses into: an unsigned transaction without witnesses, one map per input, no
output map past the outputs. -/
def Psbt.wellFormed (p : Psbt) : Bool :=
  p.tx.witness.isEmpty && p.inputs.length == p.tx.inputs.length &&
    p.outputs.length ≤ p.tx.outputs.length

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

/-- Whether the network's base58 addresses are the mainnet ones (`NetworkKind::from`). -/
def BitcoinNetwork.isMainKind : BitcoinNetwork → Bool
  | .mainnet => true
  | _ => false

/-- The version byte of a base58 address, P2SH or P2PKH, mainnet or not
(`SCRIPT_ADDRESS_PREFIX_*`, `PUBKEY_ADDRESS_PREFIX_*`). -/
def legacyPrefix (scriptHash main : Bool) : UInt8 :=
  match scriptHash, main with
  | false, true => 0
  | false, false => 111
  | true, true => 5
  | true, false => 196

/-- An external P2SH (`sh:`) or P2PKH (`pkh:`) script with a 20-byte hash in lowercase hex, as
`Pay2Vout.script` names it: whether it is P2SH, and the hash. -/
def Script.legacyHash? : Script → Option (Bool × List UInt8)
  | .other t => match t.splitOn ":" with
    | [k, h] =>
      let sh? := if k == "pkh" then some false else if k == "sh" then some true else none
      match sh?, Hex.toBytes? h with
      | some sh, some b => if b.length == 20 && Hex.ofBytes b == h then some (sh, b) else none
      | _, _ => none
    | _ => none
  | _ => none

/-- Address text of an output script on `network` (symbolic): none for `OP_RETURN`; a segwit
output is the network's prefix, its kind and a payload (the key's name, or the hex of the
taproot key digest's tag and data); a P2PKH or P2SH output is its base58 data in hex (the
version byte of the network's kind, then the hash; no checksum); any other external script is
its own text. -/
def Script.address? (network : BitcoinNetwork) (s : Script) : Option String :=
  match s, s.legacyHash? with
  | .p2wpkh k, _ => some s!"{network.hrp}:wpkh:{k}"
  | .p2tr k, _ => some s!"{network.hrp}:tr:{Hex.ofBytes (Bytes.ofString (k.tag ++ "|" ++ k.data))}"
  | .opReturn _, _ => none
  | .other _, some (sh, h) => some (Hex.ofBytes (legacyPrefix sh network.isMainKind :: h))
  | .other t, none => some t

/-- Hex of an output script (symbolic: the hex of its encoding). -/
def Script.hex (s : Script) : String := Hex.ofBytes (encode s).toUTF8.toList

/-! ## Serialized sizes (rust-bitcoin's consensus encoding) -/

/-- A `VarInt`: one byte below `0xFD`, then 3, 5 or 9 bytes. -/
def varIntLen (n : Nat) : Nat :=
  if n < 0xFD then 1 else if n ≤ 0xFFFF then 3 else if n ≤ 0xFFFFFFFF then 5 else 9

/-- Bytes of an output script: P2WPKH 22, P2TR 34, an `OP_RETURN` with its 32-byte push 34 and
without data `OP_RETURN OP_0` (`new_op_return([])`) 2, P2PKH 25, P2SH 23; another external
script counts as P2WPKH. -/
def Script.byteLen (s : Script) : Nat :=
  match s, s.legacyHash? with
  | .p2wpkh _, _ => 22
  | .p2tr _, _ => 34
  | .opReturn (some _), _ => 34
  | .opReturn none, _ => 2
  | .other _, some (false, _) => 25
  | .other _, some (true, _) => 23
  | .other _, none => 22

/-- A transaction without its witnesses: version, inputs (outpoint, empty script, sequence),
outputs (value, script) and lock time. -/
def Tx.baseLen (tx : Tx) : Nat :=
  4 + varIntLen tx.inputs.length + 41 * tx.inputs.length + varIntLen tx.outputs.length
    + (tx.outputs.map fun o => 8 + varIntLen o.script.byteLen + o.script.byteLen).sum + 4

/-- `MAX_VEC_SIZE`: the most bytes rust-bitcoin decodes into one vector, and the most a PSBT's
global map can take to be parsed back. -/
def maxVecSize : Nat := 4000000

/-- The serialized global map of a PSBT whose RGB data are stripped: the unsigned transaction's
pair (a 2-byte key), the `PSBT_GLOBAL_TX_MODIFIABLE` pair `set_as_unmodifiable` adds (4 bytes),
and the separator. -/
def Psbt.globalMapLen (p : Psbt) (unmodifiable : Bool) : Nat :=
  2 + varIntLen p.tx.baseLen + p.tx.baseLen + (if unmodifiable then 4 else 0) + 1

end Rgb
