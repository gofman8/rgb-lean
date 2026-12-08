import Rgb.Core.Collections

/-!
# Bitcoin transactions

The part of Bitcoin that RGB uses: outpoints, outputs, transactions and their
ids. Scripts are kept only as far as RGB reads them: key-path outputs of the
wallet, taproot output keys (which may carry a tapret commitment) and
`OP_RETURN` outputs (which may carry an opret commitment). A signature signs the
message of BIP 143 (segwit v0) or BIP 341 (taproot) for its sighash type: what
the input commits to of the transaction and of the outputs it spends.
-/

namespace Rgb

/-- Satoshi amounts. -/
abbrev Sats := UInt64

/-- A Bitcoin transaction id. -/
structure Txid where
  d : Digest
  deriving DecidableEq, Ord, Hashable, Inhabited, Repr

instance : ToString Txid := ⟨fun t => toString t.d⟩
instance : Encode Txid := ⟨fun t => encode t.d⟩

/-- A transaction output reference. -/
structure Outpoint where
  txid : Txid
  vout : UInt32
  deriving DecidableEq, Ord, Hashable, Inhabited, Repr

instance : ToString Outpoint := ⟨fun o => s!"{o.txid}:{o.vout}"⟩
instance : Encode Outpoint := ⟨fun o => encField (encode o.txid ++ encode o.vout)⟩

/-- The outpoint a coinbase input spends (`OutPoint::null`); no transaction has its txid. -/
def Outpoint.null : Outpoint := ⟨⟨Digest.of "null" []⟩, 0xFFFFFFFF⟩

/-- Output scripts, as far as RGB reads them. -/
inductive Script where
  /-- Segwit v0 key hash output of a wallet key (`wpkh`). -/
  | p2wpkh (key : String)
  /-- Taproot output; `outputKey` is the tweaked key that appears on chain. -/
  | p2tr (outputKey : Digest)
  /-- `OP_RETURN` output; `data` is the pushed payload, if any. -/
  | opReturn (data : Option Digest)
  /-- Any other script: an external address, whose address type the model does not keep. -/
  | other (s : String)
  deriving DecidableEq, Ord, Hashable, Inhabited, Repr

instance : Encode Script := ⟨fun
  | .p2wpkh k => "W" ++ encode k
  | .p2tr k => "T" ++ encode k
  | .opReturn d => "R" ++ encode d
  | .other s => "O" ++ encode s⟩

def Script.isOpReturn : Script → Bool
  | .opReturn _ => true
  | _ => false

def Script.isTaproot : Script → Bool
  | .p2tr _ => true
  | _ => false

/-- A further signature of a script-path witness: its message and sighash type. -/
structure CoSig where
  msg : Digest
  ty : Nat
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

instance : Encode CoSig := ⟨fun c => encField (encode c.msg ++ encode c.ty)⟩

/-- A signature (symbolic): the key that makes it, named by the single-key `script` it controls,
the message it signs (a sighash, `Tx.sighashV0` or `Tx.sighashTaproot`), the sighash type it
carries (taproot's DEFAULT `0` adds no byte) and, on a taproot script path, the leaf. A witness
of a leaf that takes several signatures (`multi_a`) names the spent script and carries the first
signature here and the others in `cosigs`. -/
structure TxSig where
  script : Script
  msg : Digest
  ty : Nat
  leaf : Option Digest := none
  cosigs : List CoSig := []
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

instance : Encode TxSig := ⟨fun s => encField (encode s.script ++ encode s.msg ++ encode s.ty ++
  encode s.leaf ++ if s.cosigs.isEmpty then "" else encode s.cosigs)⟩

/-- The sighash types of taproot (`TapSighashType`): DEFAULT `0`, then ALL, NONE and SINGLE,
alone or with ANYONECANPAY. -/
def tapSighashType (n : Nat) : Bool := [0, 1, 2, 3, 0x81, 0x82, 0x83].contains n

/-- The standard ECDSA sighash types (`EcdsaSighashType`). -/
def ecdsaSighashType (n : Nat) : Bool := [1, 2, 3, 0x81, 0x82, 0x83].contains n

/-- Tags of the model's sighash digests: BIP 143's double SHA-256 and BIP 341's tagged hash. -/
def Tag.sighashV0 : String := "bitcoin:sighash-segwit-v0"
def Tag.tapSighash : String := "TapSighash"

structure TxIn where
  prevout : Outpoint
  sequence : UInt32 := 0xFFFFFFFD
  deriving DecidableEq, Ord, Hashable, Inhabited, Repr

structure TxOut where
  value : Sats
  script : Script
  deriving DecidableEq, Ord, Hashable, Inhabited, Repr

instance : Encode TxIn := ⟨fun i => encField (encode i.prevout ++ encode i.sequence)⟩
instance : Encode TxOut := ⟨fun o => encField (encode o.value ++ encode o.script)⟩

structure Tx where
  version : UInt32 := 2
  inputs : List TxIn
  outputs : List TxOut
  lockTime : UInt32 := 0
  /-- Each input's final witness, `[]` when no input has one; the txid does not cover it. -/
  witness : List (Option TxSig) := []
  deriving DecidableEq, Hashable, Inhabited, Repr

instance : Encode Tx :=
  ⟨fun t => encField (encode t.version ++ encode t.inputs ++ encode t.outputs ++ encode t.lockTime)⟩

namespace Tx

def txid (tx : Tx) : Txid := ⟨Digest.of Tag.txid [encode tx]⟩

def outpoint (tx : Tx) (vout : Nat) : Outpoint := ⟨tx.txid, vout.toUInt32⟩

def spends (tx : Tx) (o : Outpoint) : Bool := tx.inputs.any (·.prevout == o)

/-- A coinbase (`is_coinbase`): one input, spending the null outpoint. -/
def isCoinbase (tx : Tx) : Bool := tx.inputs.map (·.prevout) == [Outpoint.null]

def outputAt? (tx : Tx) (vout : UInt32) : Option TxOut := tx.outputs[vout.toNat]?

def totalOut (tx : Tx) : Nat := (tx.outputs.map (·.value.toNat)).sum

/-- Virtual size in the model's fixed size formula: 11 + 58 per input + 43 per output. -/
def vsizeOf (inputs outputs : Nat) : Nat := 11 + 58 * inputs + 43 * outputs

def vsize (tx : Tx) : Nat := vsizeOf tx.inputs.length tx.outputs.length

/-- Two transactions conflict when they spend a common outpoint. -/
def conflicts (a b : Tx) : Bool := a.inputs.any fun i => b.spends i.prevout

/-- The transaction without witnesses. -/
def unsigned (tx : Tx) : Tx := { tx with witness := [] }

/-- The transaction with the witnesses `ws`, one per input; none at all serializes as no
witness (BIP 144). -/
def withWitness (tx : Tx) (ws : List (Option TxSig)) : Tx :=
  if ws.all (·.isNone) then tx.unsigned else { tx with witness := ws }

/-- Inputs, each with a witness (`donation_signed_tx`). -/
def fullySigned (tx : Tx) : Bool :=
  !tx.inputs.isEmpty && tx.witness.length == tx.inputs.length && tx.witness.all (·.isSome)

/-- BIP 143's message (`segwit_v0_encode_signing_data_to`) for input `k` spending `spent` under
sighash type `ty`: the version; every outpoint unless ANYONECANPAY, every sequence unless
ANYONECANPAY, NONE or SINGLE; the input's outpoint and sequence, the spent script and amount;
every output, none under NONE, the input's own under SINGLE (none past the outputs); the lock
time and the type. -/
def sighashV0 (tx : Tx) (k : Nat) (spent : TxOut) (ty : Nat) : Digest :=
  let acp := ty &&& 0x80 != 0
  let base := ty &&& 0x1f
  let outputs : Option (List TxOut) :=
    if base == 2 then none else if base == 3 then tx.outputs[k]?.map ([·]) else some tx.outputs
  Digest.of Tag.sighashV0 [encode tx.version,
    encode (if acp then none else some (tx.inputs.map (·.prevout))),
    encode (if acp || base == 2 || base == 3 then none else some (tx.inputs.map (·.sequence))),
    encode tx.inputs[k]?, encode spent.script, encode spent.value, encode outputs,
    encode tx.lockTime, encode ty]

/-- BIP 341's message (`taproot_encode_signing_data_to`) for input `k` under sighash type `ty`,
`spent` being the outputs the inputs spend as known, `leaf` a script path's: the type, version
and lock time; unless ANYONECANPAY every input's outpoint, sequence, amount and script, all
needed; every output unless NONE or SINGLE; whether it is a script path; under ANYONECANPAY the
input's outpoint, sequence, amount and script, else its index; under SINGLE the input's own
output, which must exist (`SingleMissingOutput`); the leaf. -/
def sighashTaproot (tx : Tx) (k : Nat) (spent : List (Option TxOut)) (ty : Nat)
    (leaf : Option Digest) : Option Digest := do
  let acp := ty &&& 0x80 != 0
  let base := ty &&& 0x03
  let all ← if acp then pure none else if spent.length != tx.inputs.length then none
    else some <$> (tx.inputs.zip spent).mapM fun (i, o) => o.map (i, ·)
  let own ← if !acp then pure none
    else some <$> (tx.inputs[k]?).bind fun i => (spent[k]?).join.map (i, ·)
  let single ← if base == 3 then some <$> tx.outputs[k]? else pure none
  return Digest.of Tag.tapSighash [encode ty, encode tx.version, encode tx.lockTime, encode all,
    encode (if base == 2 || base == 3 then none else some tx.outputs), encode leaf.isSome,
    encode own, encode (if acp then none else some k), encode single, encode leaf]

/-- The signature of input `k` by the key of the output it spends, under the default sighash type
of the output's algorithm (taproot's DEFAULT, else ALL), as an owner signing alone makes it;
`spent` are the outputs the inputs spend. -/
def ownerSig (tx : Tx) (k : Nat) (spent : List (Option TxOut)) : Option TxSig := do
  let o ← (spent[k]?).join
  if o.script.isTaproot then
    return { script := o.script, msg := ← tx.sighashTaproot k spent 0 none, ty := 0 }
  return { script := o.script, msg := tx.sighashV0 k o 1, ty := 1 }

/-- Input `k` may spend output `k` of `spent` (the outputs the inputs spend, in order): its
witness is signed by the key of the spent script, over the message of the script's algorithm
under the signature's sighash type (`sighashTaproot`, its leaf's for a script path, on a taproot
output; `sighashV0`, with a standard ECDSA type, on any other); each further signature of a
script path signs its own message under its own type; an `OP_RETURN` output is never
spendable. -/
def witnessSatisfies (tx : Tx) (k : Nat) (spent : List TxOut) : Bool :=
  match (tx.witness[k]?).join, spent[k]? with
  | some w, some o =>
    let tap (ty : Nat) (msg : Digest) : Bool :=
      tapSighashType ty && tx.sighashTaproot k (spent.map some) ty w.leaf == some msg
    !o.script.isOpReturn && w.script == o.script && (w.leaf.isSome || w.cosigs.isEmpty) &&
      if o.script.isTaproot then tap w.ty w.msg && w.cosigs.all fun c => tap c.ty c.msg
      else ecdsaSighashType w.ty && w.leaf.isNone && w.msg == tx.sighashV0 k o w.ty
  | _, _ => false

/-- `MergeReveal for Tx`: per input the copy with a witness, the stored one `a` on a tie. -/
def mergeReveal (a b : Tx) : Tx :=
  a.withWitness ((List.range a.inputs.length).map fun k =>
    (a.witness[k]?).join <|> (b.witness[k]?).join)

end Tx

/-- Bitcoin networks supported by rgb-lib (`BitcoinNetwork`). -/
inductive BitcoinNetwork where
  | mainnet
  | testnet
  | testnet4
  | signet
  | regtest
  | signetCustom
  deriving DecidableEq, Repr, Inhabited

/-- The layer 1 an RGB contract lives on. -/
inductive Layer1 where
  | bitcoin
  | liquid
  deriving DecidableEq, Repr, Inhabited

/-- Lowercase name of a layer 1 (`Display`). -/
instance : ToString Layer1 := ⟨fun | .bitcoin => "bitcoin" | .liquid => "liquid"⟩

/-- Chain and network a contract is bound to (`ChainNet`, wire values 0..7). -/
inductive ChainNet where
  | bitcoinMainnet
  | bitcoinTestnet3
  | bitcoinTestnet4
  | bitcoinSignet
  | bitcoinRegtest
  | liquidMainnet
  | liquidTestnet
  | bitcoinSignetCustom
  deriving DecidableEq, Repr, Inhabited

namespace ChainNet

/-- Wire value of the chain net. -/
def code : ChainNet → Nat
  | bitcoinMainnet => 0 | bitcoinTestnet3 => 1 | bitcoinTestnet4 => 2 | bitcoinSignet => 3
  | bitcoinRegtest => 4 | liquidMainnet => 5 | liquidTestnet => 6 | bitcoinSignetCustom => 7

/-- Invoice and display prefix. -/
def prefix_ : ChainNet → String
  | bitcoinMainnet => "bc" | bitcoinTestnet3 => "tb3" | bitcoinTestnet4 => "tb4"
  | bitcoinRegtest => "bcrt" | bitcoinSignet => "sb" | bitcoinSignetCustom => "sbc"
  | liquidMainnet => "lq" | liquidTestnet => "tl"

def all : List ChainNet :=
  [bitcoinMainnet, bitcoinTestnet3, bitcoinTestnet4, bitcoinSignet, bitcoinRegtest,
    liquidMainnet, liquidTestnet, bitcoinSignetCustom]

/-- Parse a prefix, ignoring case (`ChainNet::from_str`). -/
def ofPrefix? (s : String) : Option ChainNet := all.find? (·.prefix_ == s.toLower)

def layer1 : ChainNet → Layer1
  | liquidMainnet | liquidTestnet => .liquid
  | _ => .bitcoin

/-- Default signet and custom signet share the signet chain hash. -/
def chainHashName : ChainNet → String
  | bitcoinMainnet => "bitcoin" | bitcoinTestnet3 => "testnet3" | bitcoinTestnet4 => "testnet4"
  | bitcoinSignet | bitcoinSignetCustom => "signet" | bitcoinRegtest => "regtest"
  | liquidMainnet => "liquid" | liquidTestnet => "liquid-testnet"

instance : Encode ChainNet := ⟨fun c => encode c.code⟩

end ChainNet

/-- The chain net rgb-lib binds to each Bitcoin network. -/
def BitcoinNetwork.chainNet : BitcoinNetwork → ChainNet
  | .mainnet => .bitcoinMainnet
  | .testnet => .bitcoinTestnet3
  | .testnet4 => .bitcoinTestnet4
  | .signet => .bitcoinSignet
  | .regtest => .bitcoinRegtest
  | .signetCustom => .bitcoinSignetCustom

/-- Unix time of the first block of each layer 1 (`Layer1::genesis_timestamp`). -/
def Layer1.genesisTimestamp : Layer1 → Int
  | .bitcoin => 1231006505
  | .liquid => 1296692202

end Rgb
