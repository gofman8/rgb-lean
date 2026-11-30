import Rgb.Bitcoin.Merkle

/-!
# Chain scenarios

Checks of the simulated chain that the RGB scenarios rely on, and the rules it relays
transactions by.
-/

namespace Rgb.Examples.ChainScenario

open Rgb

def alice : Script := .p2wpkh "alice"
def bob : Script := .p2wpkh "bob"

def funded : Chain × Outpoint := ({} : Chain).fund alice 100000
def c0 : Chain := funded.1
def coin : Outpoint := funded.2

def pay : Tx := { inputs := [⟨coin, 0xFFFFFFFD⟩], outputs := [⟨60000, bob⟩, ⟨39000, alice⟩] }
def payAgain : Tx := { inputs := [⟨coin, 0xFFFFFFFD⟩], outputs := [⟨99000, bob⟩] }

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
  { inputs := [⟨rich.2, 0⟩], outputs := [⟨out.toUInt64, bob⟩] }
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
