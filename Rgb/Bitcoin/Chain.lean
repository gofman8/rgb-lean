import Rgb.Bitcoin.Tx

/-!
# A Bitcoin chain for scenarios

A minimal ledger: confirmed blocks, a mempool and the set of unspent outputs.
It answers what RGB asks layer 1: is a witness transaction mined, at which
height, with how many confirmations, and is an outpoint still unspent. Blocks
carry no proof of work; reorganisations are modelled by `rollback`.
-/

namespace Rgb

/-- Position of a mined witness transaction (`WitnessPos`): its layer 1, its block height
(at least 1) and the block time. -/
structure WitnessPos where
  layer1 : Layer1
  height : Nat
  timestamp : Int
  deriving DecidableEq, Repr, Inhabited

namespace WitnessPos

/-- A position, none when its time is before the layer's first block (`WitnessPos::with`). -/
def ofLayer (l : Layer1) (height : Nat) (timestamp : Int) : Option WitnessPos :=
  if timestamp < l.genesisTimestamp then none else some ⟨l, height, timestamp⟩

def bitcoin (height : Nat) (timestamp : Int) : Option WitnessPos :=
  ofLayer .bitcoin height timestamp
def liquid (height : Nat) (timestamp : Int) : Option WitnessPos :=
  ofLayer .liquid height timestamp

/-- Seconds within which a Bitcoin position goes after a Liquid one (`BLOCK_TIME`). -/
def blockTime : Int := 600

/-- Consensus order (`Ord for WitnessPos`): by height on one layer, by time across layers,
and a Bitcoin position after a Liquid one less than `blockTime` apart. -/
def cmp (a b : WitnessPos) : Ordering :=
  if a.layer1 == b.layer1 then compare a.height b.height
  else if a.layer1 == .bitcoin && (a.timestamp - b.timestamp).natAbs < blockTime then .gt
  else if a.layer1 == .liquid && (b.timestamp - a.timestamp).natAbs < blockTime then .lt
  else compare a.timestamp b.timestamp

instance : Ord WitnessPos := ⟨cmp⟩

end WitnessPos

/-- Consensus status of a witness transaction (`WitnessOrd`), ordered as in RGB:
mined before tentative before ignored before archived. -/
inductive WitnessOrd where
  | mined (pos : WitnessPos)
  | tentative
  | ignored
  | archived
  deriving DecidableEq, Ord, Repr, Inhabited

/-- Witness state other than `archived` takes part in contract state. -/
def WitnessOrd.isValid : WitnessOrd → Bool
  | .archived => false
  | _ => true

structure Block where
  height : Nat
  timestamp : Int
  txs : List Tx
  deriving Repr, Inhabited

/-- Most sats there can be (`MAX_MONEY`): 21 million bitcoin. -/
def maxMoney : Nat := 21000000 * 100000000

/-- Confirmations a coinbase output needs before a transaction may spend it
(`COINBASE_MATURITY`). -/
def coinbaseMaturity : Nat := 100

/-- Why the chain refuses a transaction. -/
inductive BroadcastError where
  | missingInput (o : Outpoint)
  | inputSpent (o : Outpoint)
  | conflictInMempool (o : Outpoint)
  | noInputs
  | noOutputs
  /-- The outputs hold more than `maxMoney` together. -/
  | outputsTooLarge (total : Nat)
  /-- The transaction spends an outpoint twice. -/
  | duplicateInput (o : Outpoint)
  /-- A coinbase transaction never enters the mempool ("coinbase"). -/
  | coinbase
  /-- The transaction spends an immature coinbase output
  ("bad-txns-premature-spend-of-coinbase"). -/
  | prematureCoinbaseSpend (o : Outpoint)
  | valueExceedsInputs (inputs outputs : Nat)
  /-- The fee is below the mempool's minimum for the size ("min relay fee not met"). -/
  | minFeeNotMet (fee minFee : Nat)
  /-- The fee is above `sendrawtransaction`'s maximum ("Fee exceeds maximum configured"). -/
  | maxFeeExceeded (fee maxFee : Nat)
  /-- The input spending `o` lacks the signature of the key of its script over the message of
  its sighash type ("mandatory-script-verify-flag-failed"). -/
  | scriptVerifyFailed (o : Outpoint)
  deriving DecidableEq, Repr

structure Chain where
  blocks : List Block := []
  mempool : List Tx := []
  /-- Time of the next block. -/
  clock : Int := 1700000000
  /-- Lowest fee rate the mempool accepts, in sat/vB; 0 accepts any. -/
  minFeeRate : Nat := 0
  /-- Highest fee rate `sendrawtransaction` accepts, in sat/vB (its `maxfeerate`). -/
  maxFeeRate : Nat := 10000
  deriving Repr, Inhabited

namespace Chain

def height (c : Chain) : Nat := c.blocks.length

def minedTxs (c : Chain) : List (Tx × Block) :=
  c.blocks.flatMap fun b => b.txs.map (·, b)

def findMined? (c : Chain) (t : Txid) : Option (Tx × Block) :=
  c.minedTxs.find? fun (tx, _) => tx.txid == t

def findMempool? (c : Chain) (t : Txid) : Option Tx := c.mempool.find? (·.txid == t)

def findTx? (c : Chain) (t : Txid) : Option Tx :=
  (c.findMined? t).map (·.1) <|> c.findMempool? t

/-- Confirmations of a transaction: 0 while in the mempool or unknown. -/
def confirmations (c : Chain) (t : Txid) : Nat :=
  match c.findMined? t with
  | some (_, b) => c.height - b.height + 1
  | none => 0

/-- What an indexer answers for a witness id (`WitnessStatus::witness_ord`), a Bitcoin position. -/
def witnessOrd (c : Chain) (t : Txid) : WitnessOrd :=
  match c.findMined? t with
  | some (_, b) => .mined ⟨.bitcoin, b.height, b.timestamp⟩
  | none => if (c.findMempool? t).isSome then .tentative else .archived

/-- All transactions the chain knows, mined first. -/
def allTxs (c : Chain) : List Tx := c.minedTxs.map (·.1) ++ c.mempool

/-- An output exists when a known transaction created it. -/
def output? (c : Chain) (o : Outpoint) : Option TxOut :=
  (c.findTx? o.txid).bind (·.outputAt? o.vout)

/-- The transaction that spends `o`, if any (mined or in the mempool). -/
def spender? (c : Chain) (o : Outpoint) : Option Tx := c.allTxs.find? (·.spends o)

def isUnspent (c : Chain) (o : Outpoint) : Bool := (c.output? o).isSome && (c.spender? o).isNone

/-- An output is mature unless a coinbase made it less than `coinbaseMaturity` confirmations ago
(BDK's `is_mature`; the mempool's rule for a spend in the next block). -/
def isMature (c : Chain) (o : Outpoint) : Bool :=
  !((c.findTx? o.txid).any Tx.isCoinbase) || c.confirmations o.txid ≥ coinbaseMaturity

/-- Sats of the known outputs a transaction spends. -/
def inputValue (c : Chain) (tx : Tx) : Nat :=
  ((tx.inputs.filterMap fun i => c.output? i.prevout).map (·.value.toNat)).sum

/-- Add a transaction to the mempool, refusing what a node's mempool refuses. -/
def broadcast (c : Chain) (tx : Tx) : Except BroadcastError Chain := do
  if tx.inputs.isEmpty then throw .noInputs
  if tx.outputs.isEmpty then throw .noOutputs
  if tx.totalOut > maxMoney then throw (.outputsTooLarge tx.totalOut)
  let prevouts := tx.inputs.map (·.prevout)
  if let some o := prevouts.find? (prevouts.count · > 1) then throw (.duplicateInput o)
  if tx.isCoinbase then throw .coinbase
  let mut inValue := 0
  for i in tx.inputs do
    match c.output? i.prevout with
    | none => throw (.missingInput i.prevout)
    | some out =>
      inValue := inValue + out.value.toNat
      if (c.mempool.find? (·.spends i.prevout)).isSome then throw (.conflictInMempool i.prevout)
      if (c.spender? i.prevout).isSome then throw (.inputSpent i.prevout)
  if let some o := prevouts.find? (!c.isMature ·) then throw (.prematureCoinbaseSpend o)
  if tx.totalOut > inValue then throw (.valueExceedsInputs inValue tx.totalOut)
  let minFee := c.minFeeRate * tx.vsize
  if inValue - tx.totalOut < minFee then throw (.minFeeNotMet (inValue - tx.totalOut) minFee)
  -- the scripts last, as a node runs them after its other checks
  let spent := tx.inputs.filterMap (c.output? ·.prevout)
  for (i, k) in tx.inputs.zipIdx do
    if !tx.witnessSatisfies k spent then throw (.scriptVerifyFailed i.prevout)
  return { c with mempool := c.mempool ++ [tx] }

/-- Broadcast through a node (`sendrawtransaction`): the mempool's rules, then a fee of at most
`maxFeeRate` for the size. -/
def sendRaw (c : Chain) (tx : Tx) : Except BroadcastError Chain := do
  let c' ← c.broadcast tx
  let fee := c.inputValue tx - tx.totalOut
  let maxFee := c.maxFeeRate * tx.vsize
  if fee > maxFee then throw (.maxFeeExceeded fee maxFee)
  return c'

/-- Mine the whole mempool into a new block. -/
def mine (c : Chain) : Chain :=
  { c with
    blocks := c.blocks ++ [⟨c.height + 1, c.clock, c.mempool⟩]
    mempool := []
    clock := c.clock + 600 }

/-- Mine `n` blocks. -/
def mineN (c : Chain) : Nat → Chain
  | 0 => c
  | n + 1 => (c.mine).mineN n

/-- Fund an address from outside the scenario, mined at once: a transaction without inputs, as a
miner's wallet pays in regtest; its outputs are mature at once. -/
def fund (c : Chain) (script : Script) (value : Sats) (salt : Nat := 0) : Chain × Outpoint :=
  let tx : Tx := { inputs := [], outputs := [⟨value, script⟩], lockTime := salt.toUInt32 }
  let c' := { c with mempool := c.mempool ++ [tx] }.mine
  (c', tx.outpoint 0)

/-- Mine the mempool into a new block whose coinbase pays `value` to `script`. The coinbase's
lock time holds the block's height, which keeps its id unique as BIP 34's height does. -/
def mineTo (c : Chain) (script : Script) (value : Sats) : Chain × Outpoint :=
  let cb : Tx := { inputs := [⟨Outpoint.null, 0xFFFFFFFF⟩], outputs := [⟨value, script⟩]
                   lockTime := (c.height + 1).toUInt32 }
  ({ c with mempool := cb :: c.mempool }.mine, cb.outpoint 0)

/-- Drop the last `n` blocks: their transactions other than coinbases return to the mempool,
ahead of it. The mempool then keeps, in order, the transactions whose inputs exist and are mature
(`removeForReorg`): a spend of a dropped or immature coinbase leaves with its descendants. -/
def rollback (c : Chain) (n : Nat) : Chain :=
  let keep := c.blocks.length - n
  let dropped := ((c.blocks.drop keep).flatMap (·.txs)).filter (!·.isCoinbase)
  let keeps (acc : Chain) (tx : Tx) : Bool :=
    tx.inputs.all fun i => (acc.output? i.prevout).isSome && acc.isMature i.prevout
  (dropped ++ c.mempool).foldl (fun acc tx => if keeps acc tx then
      { acc with mempool := acc.mempool ++ [tx] } else acc)
    { c with blocks := c.blocks.take keep, mempool := [] }

/-- The transaction signed on each input by the owner of the output it spends (a scenario's
spend made outside any wallet), under its algorithm's default sighash type (`Tx.ownerSig`). -/
def ownerSigned (c : Chain) (tx : Tx) : Tx :=
  let spent := tx.inputs.map (c.output? ·.prevout)
  tx.withWitness ((List.range tx.inputs.length).map (tx.ownerSig · spent))

/-- Remove a transaction from the mempool (it was replaced or evicted). -/
def evict (c : Chain) (t : Txid) : Chain := { c with mempool := c.mempool.filter (·.txid != t) }

end Chain

end Rgb
