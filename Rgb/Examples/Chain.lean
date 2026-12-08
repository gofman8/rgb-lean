import Rgb.Consensus.Resolver

/-!
# Chain scenarios

Checks of the simulated chain that the RGB scenarios rely on, the rules it relays
transactions by, and witness positions on Bitcoin and Liquid.
-/

namespace Rgb.Examples.ChainScenario

open Rgb

def alice : Script := .p2wpkh "alice"
def bob : Script := .p2wpkh "bob"

def funded : Chain × Outpoint := ({} : Chain).fund alice 100000
def c0 : Chain := funded.1
def coin : Outpoint := funded.2

/-- Alice pays Bob, signed by her key; `payAgain` pays all to Bob. -/
def pay : Tx :=
  c0.ownerSigned { inputs := [⟨coin, 0xFFFFFFFD⟩], outputs := [⟨60000, bob⟩, ⟨39000, alice⟩] }
def payAgain : Tx := c0.ownerSigned { inputs := [⟨coin, 0xFFFFFFFD⟩], outputs := [⟨99000, bob⟩] }

def c1 : Chain := (c0.broadcast pay).toOption.getD c0

-- the funding transaction is mined at height 1
#guard c0.height == 1
#guard c0.confirmations coin.txid == 1
#guard c0.isUnspent coin

-- a payment enters the mempool: tentative, unconfirmed, the coin is spent
#guard c1.witnessOrd pay.txid == .tentative
#guard c1.confirmations pay.txid == 0
#guard !c1.isUnspent coin

-- a double spend of the same coin is refused
#guard (c1.broadcast payAgain) matches .error (.conflictInMempool _)

-- mining confirms the payment; more blocks add confirmations
#guard (c1.mine.witnessOrd pay.txid) matches .mined _
#guard (c1.mineN 6).confirmations pay.txid == 6

-- an unknown transaction is archived
#guard c1.witnessOrd payAgain.txid == .archived

-- spending more than the inputs hold is refused
#guard (c0.broadcast { inputs := [⟨coin, 0xFFFFFFFD⟩], outputs := [⟨200000, bob⟩] })
  matches .error (.valueExceedsInputs _ _)

-- a rollback returns mined transactions to the mempool
#guard ((c1.mine).rollback 1).witnessOrd pay.txid == .tentative

/-- Why the chain refused a transaction, if it did. -/
def refusal : Except BroadcastError Chain → Option BroadcastError
  | .error e => some e
  | .ok _ => none

-- a transaction spending one coin twice is refused, its value is not counted twice
def spendTwice : Tx :=
  { inputs := [⟨coin, 0xFFFFFFFD⟩, ⟨coin, 0⟩], outputs := [⟨150000, bob⟩] }
#guard refusal (c0.broadcast spendTwice) == some (.duplicateInput coin)
-- outputs may hold at most all the bitcoin there can be
def rich : Chain × Outpoint := c0.fund alice (maxMoney + 2).toUInt64 1
def spendRich (out : Nat) : Tx :=
  rich.1.ownerSigned { inputs := [⟨rich.2, 0⟩], outputs := [⟨out.toUInt64, bob⟩] }
#guard refusal (rich.1.broadcast (spendRich (maxMoney + 1)))
  == some (.outputsTooLarge (maxMoney + 1))
#guard refusal (rich.1.broadcast (spendRich maxMoney)) == none
-- `pay` leaves a fee of 1000 sats: the mempool's minimum fee rate and a node's maximum apply
#guard pay.vsize == 155
#guard refusal ({ c0 with minFeeRate := 7 }.broadcast pay) == some (.minFeeNotMet 1000 1085)
#guard refusal ({ c0 with minFeeRate := 6 }.broadcast pay) == none
#guard refusal ({ c0 with maxFeeRate := 6 }.sendRaw pay) == some (.maxFeeExceeded 1000 930)
#guard refusal ({ c0 with maxFeeRate := 7 }.sendRaw pay) == none
-- the maximum is a rule of a broadcast through a node, not of the mempool
#guard refusal ({ c0 with maxFeeRate := 6 }.broadcast pay) == none

-- every input needs the signature of its script's key over its message, checked last: for a
-- segwit v0 output BIP 143's under the signature's sighash type
/-- `key`'s signature of input 0 of `tx` spending `spent`, under sighash type `ty`. -/
def sigV0 (key : Script) (tx : Tx) (spent : TxOut := ⟨100000, alice⟩) (ty : Nat := 1) : TxSig :=
  { script := key, msg := tx.sighashV0 0 spent ty, ty }
/-- `pay` with the witness `w`. -/
def payWith (w : TxSig) : Tx := pay.withWitness [some w]
#guard pay.witness == [some (sigV0 alice pay)] && pay.unsigned.txid == pay.txid
#guard refusal (c0.broadcast pay.unsigned) == some (.scriptVerifyFailed coin)
#guard refusal (c0.broadcast (payWith (sigV0 bob pay))) == some (.scriptVerifyFailed coin)
#guard refusal (c0.broadcast (payWith (sigV0 alice payAgain))) == some (.scriptVerifyFailed coin)
#guard refusal ({ c0 with minFeeRate := 7 }.broadcast pay.unsigned) ==
  some (.minFeeNotMet 1000 1085)
-- the message commits to the spent amount: one signed over another amount is refused
#guard refusal (c0.broadcast (payWith (sigV0 alice pay ⟨100001, alice⟩))) ==
  some (.scriptVerifyFailed coin)
-- and to the sighash type the signature carries; any standard ECDSA type verifies, another not
#guard refusal (c0.broadcast (payWith { sigV0 alice pay (ty := 0x81) with ty := 1 })) ==
  some (.scriptVerifyFailed coin)
#guard [1, 2, 3, 0x81, 0x82, 0x83].all fun t =>
  refusal (c0.broadcast (payWith (sigV0 alice pay (ty := t)))) == none
#guard refusal (c0.broadcast (payWith (sigV0 alice pay (ty := 4)))) ==
  some (.scriptVerifyFailed coin)
def carol : Script := .p2wpkh "carol"
/-- Carol's coin of 50 000 sats, on `c0`. -/
def carolFunded : Chain × Outpoint := c0.fund carol 50000 1
/-- Alice's input and output 0 of `pay`, then Carol's input and her change. -/
def joint : Tx :=
  { inputs := [⟨coin, 0xFFFFFFFD⟩, ⟨carolFunded.2, 0xFFFFFFFD⟩],
    outputs := [⟨60000, bob⟩, ⟨89000, carol⟩] }
/-- `joint` with Alice's signature of `pay` under `ty` and Carol's own signature. -/
def jointWith (ty : Nat) : Tx :=
  joint.withWitness [some (sigV0 alice pay (ty := ty)),
    (carolFunded.1.ownerSigned joint).witness[1]?.join]
-- SINGLE with ANYONECANPAY commits to Alice's input and output 0 only: her signature of `pay`
-- holds in `joint`; under ALL it does not
#guard refusal (carolFunded.1.broadcast (jointWith 0x83)) == none
#guard refusal (carolFunded.1.broadcast (jointWith 1)) == some (.scriptVerifyFailed coin)
-- a taproot message commits to every spent amount and script unless ANYONECANPAY: a signature
-- over a wrong amount of Carol's input fails on Alice's
/-- Taproot outputs of Alice's and Carol's keys. -/
def tapA : Script := .p2tr (Digest.of "key" ["alice"])
def tapC : Script := .p2tr (Digest.of "key" ["carol"])
/-- Their coins of 100 000 and 50 000 sats, on `c0`. -/
def tapFunded : Chain × Outpoint × Outpoint :=
  let (c, a) := c0.fund tapA 100000 3
  let (c, b) := c.fund tapC 50000 4
  (c, a, b)
/-- Alice pays Bob 60 000 sats, Carol takes the rest but the fee. -/
def tapJoint : Tx :=
  { inputs := [⟨tapFunded.2.1, 0xFFFFFFFD⟩, ⟨tapFunded.2.2, 0xFFFFFFFD⟩],
    outputs := [⟨60000, bob⟩, ⟨89000, tapC⟩] }
/-- `tapJoint` with Alice's signature under `ty` over Carol's amount `amount`. -/
def tapWith (ty amount : Nat) : Tx :=
  let spent := [some ⟨100000, tapA⟩, some ⟨amount.toUInt64, tapC⟩]
  let msg := (tapJoint.sighashTaproot 0 spent ty none).getD default
  tapJoint.withWitness [some { script := tapA, msg, ty },
    (tapFunded.1.ownerSigned tapJoint).witness[1]?.join]
#guard refusal (tapFunded.1.broadcast (tapWith 0 50000)) == none
#guard refusal (tapFunded.1.broadcast (tapWith 0 40000)) ==
  some (.scriptVerifyFailed tapFunded.2.1)
#guard refusal (tapFunded.1.broadcast (tapWith 0x81 40000)) == none
-- a taproot signature verifies under DEFAULT, ALL, NONE and SINGLE, alone or with ANYONECANPAY
#guard [0, 1, 2, 3, 0x81, 0x82, 0x83].all fun t =>
  refusal (tapFunded.1.broadcast (tapWith t 50000)) == none
#guard refusal (tapFunded.1.broadcast (tapWith 4 50000)) ==
  some (.scriptVerifyFailed tapFunded.2.1)
/-- The outputs `tapJoint`'s inputs spend. -/
def tapSpent : List (Option TxOut) := [some ⟨100000, tapA⟩, some ⟨50000, tapC⟩]
/-- `tapJoint` with its first output only. -/
def oneOut : Tx := { tapJoint with outputs := [⟨60000, bob⟩] }
-- SINGLE needs an output at the input's index
#guard (oneOut.sighashTaproot 1 tapSpent 3 none).isNone
#guard (oneOut.sighashTaproot 1 tapSpent 1 none).isSome
#guard (oneOut.sighashTaproot 0 tapSpent 3 none).isSome
-- every spent output is needed, but only the input's own under ANYONECANPAY
#guard (tapJoint.sighashTaproot 0 [some ⟨100000, tapA⟩, none] 0 none).isNone
#guard (tapJoint.sighashTaproot 0 [some ⟨100000, tapA⟩, none] 0x81 none).isSome
-- a script path's message commits to its leaf
#guard tapJoint.sighashTaproot 0 tapSpent 0 (some default) !=
  tapJoint.sighashTaproot 0 tapSpent 0 none
-- an `OP_RETURN` output is never spent
def burnt : Chain × Outpoint := c0.fund (.opReturn none) 1000 2
#guard refusal (burnt.1.broadcast (burnt.1.ownerSigned
  { inputs := [⟨burnt.2, 0xFFFFFFFD⟩], outputs := [⟨500, bob⟩] })) ==
  some (.scriptVerifyFailed burnt.2)
-- copies of a transaction merge into the signed one (`MergeReveal`)
#guard pay.unsigned.mergeReveal pay == pay && pay.mergeReveal pay.unsigned == pay

-- a position exists from its layer's first block on (`witness_post_timestamp`)
#guard WitnessPos.bitcoin 1 (Layer1.bitcoin.genesisTimestamp - 1) == none
#guard WitnessPos.liquid 1 (Layer1.liquid.genesisTimestamp - 1) == none
#guard WitnessPos.liquid 1 Layer1.bitcoin.genesisTimestamp == none
#guard (WitnessPos.bitcoin 1 Layer1.bitcoin.genesisTimestamp).map (·.layer1) == some .bitcoin
#guard (WitnessPos.liquid 1 Layer1.liquid.genesisTimestamp).map (·.layer1) == some .liquid
#guard (WitnessPos.bitcoin 1 Layer1.liquid.genesisTimestamp).isSome
-- on one layer the height orders, whatever the times; equal heights compare equal
def btc (h : Nat) (t : Int) : WitnessPos := ⟨.bitcoin, h, t⟩
def liq (h : Nat) (t : Int) : WitnessPos := ⟨.liquid, h, t⟩
#guard compare (btc 5 1700000000) (btc 6 1600000000) == .lt
#guard compare (btc 5 1700000000) (btc 5 1600000000) == .eq
-- across layers the time orders, whatever the heights
#guard compare (liq 9 1700000000) (btc 1 1700001000) == .lt
#guard compare (btc 9 1700000000) (liq 1 1700001000) == .lt
-- less than 600 s apart a Bitcoin position goes after a Liquid one, either way round
#guard compare (btc 1 1700000000) (liq 1 1700000599) == .gt
#guard compare (liq 1 1700000599) (btc 1 1700000000) == .lt
#guard compare (btc 1 1700000000) (liq 1 1700000600) == .lt
-- a mined witness goes before a tentative one on either layer
#guard compare (WitnessOrd.mined (liq 1 1700000000)) .tentative == .lt
-- a resolver answers positions on its chain net's layer; a block before that layer's first is
-- invalid resolver data
def payMined : Chain := c1.mine
#guard ((payMined.resolver .liquidTestnet).resolveWitness pay.txid).map (·.witnessOrd)
  == .ok (.mined ⟨.liquid, 2, payMined.blocks[1]!.timestamp⟩)
def early : Chain := (({ clock := 1000 } : Chain).fund alice 100000).1
#guard ((early.resolver .bitcoinRegtest).resolveWitness coin.txid).map (·.witnessOrd)
  == .error .invalidResolverData

/-- A block whose coinbase pays 50 000 sats to Alice. -/
def cbMined : Chain × Outpoint := c0.mineTo alice 50000
def cbTx : Tx := (cbMined.1.findTx? cbMined.2.txid).getD default
def spendCb : Tx :=
  cbMined.1.ownerSigned { inputs := [⟨cbMined.2, 0xFFFFFFFD⟩], outputs := [⟨49000, bob⟩] }
-- a coinbase is first in its block, and it never enters the mempool
#guard cbTx.isCoinbase && !pay.isCoinbase
#guard (cbMined.1.blocks.getLast?.bind (·.txs.head?)) == some cbTx
#guard refusal (c0.broadcast cbTx) == some .coinbase
-- its output may be spent once it has `coinbaseMaturity` confirmations
#guard !(cbMined.1.mineN 98).isMature cbMined.2 && (cbMined.1.mineN 99).isMature cbMined.2
#guard refusal ((cbMined.1.mineN 98).broadcast spendCb) == some (.prematureCoinbaseSpend cbMined.2)
#guard refusal ((cbMined.1.mineN 99).broadcast spendCb) == none
-- an input-less funding transaction is no coinbase: its outputs are mature at once
#guard c0.isMature coin
-- a reorg drops the coinbase, and a spend that is immature again leaves the mempool
#guard ((cbMined.1.rollback 1).findTx? cbMined.2.txid).isNone
def cbSpent : Chain := ((cbMined.1.mineN 99).broadcast spendCb).toOption.getD c0
#guard (cbSpent.findMempool? spendCb.txid).isSome
#guard ((cbSpent.rollback 1).findMempool? spendCb.txid).isNone

end Rgb.Examples.ChainScenario

namespace Rgb.Examples.MerkleScenario
open Rgb

def leaves : List Digest := (List.range 5).map fun i => Digest.of "leaf" [encode i]

-- every leaf's branch leads to the root, including the repeated last leaf of an odd layer
#guard (List.range 5).all fun i =>
  rootFromBranch (leaves[i]?.getD default) i (merkleBranch leaves i) == merkleRoot leaves
-- a branch does not prove a leaf at another position
#guard rootFromBranch (leaves[1]?.getD default) 2 (merkleBranch leaves 1) != merkleRoot leaves
-- a single leaf is its own root
#guard merkleRoot [leaves[0]?.getD default] == leaves[0]?.getD default

end Rgb.Examples.MerkleScenario
