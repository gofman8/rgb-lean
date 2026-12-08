import Rgb.Bitcoin.Merkle
import Rgb.Lib.Constants
import Rgb.Lib.Keys

/-!
# BDK's view of the chain

A wallet sees the chain through its BDK wallet (`bdk_wallet` 3.2, `bdk_chain` 0.23): a graph of
the transactions an indexer reported for the wallet's scripts or the wallet broadcast, each with
the blocks it was reported in and the times it was last seen in and missing from the mempool,
and a local chain of block headers. The canonical view keeps, of transactions that conflict, the
confirmed one, else the one seen last. A transaction enters the graph only through a sync
(`Lib.Sync`) or the wallet's own broadcast.

An indexer answers per script (`blockchain.scripthash.get_history`): the transactions of the
chain paying the script or spending an output that pays it, mined ones with their block. A
Bitcoin Core node answers with its blocks, matched by their BIP158 filters when it has them, and
its mempool; no output a transaction spends comes with it.
-/

namespace Rgb.Lib

/-- Scripts BDK indexes past the last revealed one of a keychain (`DEFAULT_LOOKAHEAD`). -/
def bdkLookahead : Nat := 25

/-- A transaction of BDK's graph. -/
structure BdkTx where
  tx : Tx
  /-- Blocks an indexer reported it in. -/
  anchors : List BlockHeader := []
  /-- When it was first reported unconfirmed or broadcast (`first_seen`). -/
  firstSeen : Option Nat := none
  /-- When it was last reported unconfirmed or broadcast (`last_seen`). -/
  lastSeen : Option Nat := none
  /-- When an indexer last stopped reporting it (`last_evicted`). -/
  lastEvicted : Option Nat := none
  deriving Repr, Inhabited

/-- Evicted: missing from the mempool since it was last seen there. -/
def BdkTx.evicted (b : BdkTx) : Bool :=
  match b.lastSeen, b.lastEvicted with
  | _, none => false
  | some s, some e => e ≥ s
  | none, some _ => true

/-- A coinbase, or a funding transaction without inputs (`Chain.fund`), which the canonical view
treats as one. -/
def BdkTx.coinbase (b : BdkTx) : Bool := b.tx.isCoinbase || b.tx.inputs.isEmpty

/-- BDK's transaction graph and local chain (`TxGraph`, `LocalChain`). -/
structure BdkView where
  txs : List BdkTx := []
  /-- Outputs the transactions of the graph spend, of transactions it does not hold (floating
  `TxOut`s, fetched with each transaction reported). -/
  txouts : List (Outpoint × TxOut) := []
  /-- Headers of the indexer's best chain at the last sync. -/
  chain : List BlockHeader := []
  deriving Repr, Inhabited

/-- An output of a canonical transaction paying a script of the wallet (`LocalOutput`). -/
structure LocalOutput where
  outpoint : Outpoint
  txout : TxOut
  keychain : KeychainKind
  index : Nat
  /-- A canonical transaction spends it. -/
  isSpent : Bool
  /-- Height its transaction is confirmed at in the local chain. -/
  confirmedAt : Option Nat
  /-- Spendable: not a coinbase output with fewer than `coinbaseMaturity` confirmations in the local
  chain (`is_mature`). -/
  mature : Bool
  deriving Repr, Inhabited

/-- The canonical walk so far: canonical transactions in order, with the block they are confirmed
in, and the transactions left out. -/
structure Canon where
  canonical : List (Tx × Option BlockHeader) := []
  excluded : List Txid := []

namespace BdkView

def tx? (v : BdkView) (t : Txid) : Option BdkTx := v.txs.find? (·.tx.txid == t)

/-- An output of a graph transaction, or a floating one (`get_txout`). -/
def txout? (v : BdkView) (o : Outpoint) : Option TxOut :=
  ((v.tx? o.txid).bind (·.tx.outputAt? o.vout)) <|> v.txouts.lookup o

/-- Height of the local chain's tip. -/
def tip (v : BdkView) : Nat := (v.chain.map (·.height)).foldl max 0

/-- Graph transactions other than `tx` spending one of its inputs (`direct_conflicts`). -/
def conflicts (v : BdkView) (tx : Tx) : List Txid :=
  (v.txs.filter fun b => b.tx.txid != tx.txid && b.tx.conflicts tx).map (·.tx.txid)

/-- `t` and the graph transactions spending its outputs, transitively. -/
def descendants (v : BdkView) (t : Txid) : List Txid :=
  (List.range v.txs.length).foldl (fun acc _ =>
    let kids := v.txs.filter fun b => b.tx.inputs.any fun i => acc.contains i.prevout.txid
    acc ++ ((kids.map (·.tx.txid)).filter (!acc.contains ·)).eraseDups) [t]

/-- `mark_canonical`: `tx` and its graph ancestors, breadth first, become canonical, confirmed in
`block` if any; what conflicts with one of them is left out with its descendants. If one of them
is left out already (a double spend of itself), nothing changes. -/
def markCanonical (v : BdkView) (s : Canon) (tx : Tx) (block : Option BlockHeader) : Canon :=
    Id.run do
  let mut queue := [tx]
  let mut visited : List Txid := []
  let mut staged : List (Tx × Option BlockHeader) := []
  let mut excluded := s.excluded
  let mut doubleSpend := false
  for _ in [0:v.txs.length + 1] do
    let t :: rest := queue | break
    queue := rest
    if (s.canonical ++ staged).any (·.1.txid == t.txid) then continue
    for c in v.conflicts t do
      excluded := excluded ++ (v.descendants c).filter (!excluded.contains ·)
    if excluded.contains t.txid then
      doubleSpend := true
      continue
    staged := staged ++ [(t, block)]
    for i in t.inputs do
      if !visited.contains i.prevout.txid then
        visited := visited ++ [i.prevout.txid]
        if let some b := v.tx? i.prevout.txid then queue := queue ++ [b.tx]
  return if doubleSpend then s else { canonical := s.canonical ++ staged, excluded }

/-- The canonical transactions, with the block each is confirmed in (`CanonicalIter`,
`list_canonical_txs`): first the transactions with a block in the local chain, by descending
height then txid; then those seen unconfirmed and not evicted since, by descending time then
txid; then the rest with a block, as unconfirmed, unless coinbases or evicted. An ancestor of a
confirmed transaction is confirmed, in its own block if the local chain holds it. -/
def canonical (v : BdkView) : List (Tx × Option BlockHeader) := Id.run do
  let desc (k : BdkTx → Nat) (a b : BdkTx) : Bool :=
    k a > k b || (k a == k b && compare a.tx.txid b.tx.txid != .lt)
  let top (b : BdkTx) : Nat := (b.anchors.map (·.height)).foldl max 0
  let decided (s : Canon) (t : Txid) : Bool :=
    s.canonical.any (·.1.txid == t) || s.excluded.contains t
  let mut s : Canon := {}
  let mut leftover : List BdkTx := []
  for b in (v.txs.filter (!·.anchors.isEmpty)).mergeSort (desc top) do
    if decided s b.tx.txid then continue
    match b.anchors.find? v.chain.contains with
    | some h => s := v.markCanonical s b.tx (some h)
    | none => leftover := leftover ++ [b]
  let seen := v.txs.filter fun b => b.lastSeen.isSome && !b.evicted
  for b in seen.mergeSort (desc (·.lastSeen.getD 0)) do
    if !decided s b.tx.txid then s := v.markCanonical s b.tx none
  for b in leftover do
    if !decided s b.tx.txid && !b.coinbase && !b.evicted then s := v.markCanonical s b.tx none
  -- one confirmed through a descendant shows its own block when the local chain holds it
  return s.canonical.map fun (tx, h) =>
    (tx, h.map fun b => ((v.tx? tx.txid).bind (·.anchors.find? v.chain.contains)).getD b)

/-- The fee of a transaction whose spent outputs the graph holds (`calculate_fee`); a coinbase
pays none. -/
def fee? (v : BdkView) (tx : Tx) : Option Nat :=
  if tx.isCoinbase then some 0 else
  (tx.inputs.mapM (v.txout? ·.prevout)).map fun outs => (outs.map (·.value.toNat)).sum - tx.totalOut

/-- Whether BDK knows transaction `t` but does not hold it as canonical: it was replaced or evicted
before confirming (`bdk_dropped_tx`). -/
def dropped (v : BdkView) (t : Txid) : Bool :=
  (v.tx? t).isSome && !(v.canonical.any (·.1.txid == t))

/-- Outputs of canonical transactions paying a script `owner` indexes, by keychain (external first),
index and outpoint (`list_output`). -/
def outputs (v : BdkView) (owner : Script → Option (KeychainKind × Nat)) : List LocalOutput :=
  let canon := v.canonical
  let mature (tx : Tx) (h : Option BlockHeader) : Bool :=
    !tx.isCoinbase || h.any fun b => v.tip + 1 ≥ b.height + coinbaseMaturity
  let outs := canon.flatMap fun (tx, h) => tx.outputs.zipIdx.filterMap fun (o, i) =>
    (owner o.script).map fun (kc, idx) =>
      ⟨tx.outpoint i, o, kc, idx, canon.any (·.1.spends (tx.outpoint i)), h.map (·.height),
       mature tx h⟩
  let kc (o : LocalOutput) : Nat := if o.keychain == .external then 0 else 1
  outs.mergeSort fun a b => kc a < kc b || (kc a == kc b && (a.index < b.index ||
    (a.index == b.index && compare a.outpoint b.outpoint != .gt)))

/-- Add a transaction, or what is new about one: another block, a later sighting or eviction. -/
def insert (v : BdkView) (tx : Tx) (anchor : Option BlockHeader := none) (seen : Option Nat := none)
    (evicted : Option Nat := none) : BdkView :=
  let later (a b : Option Nat) : Option Nat := match a, b with
    | some x, some y => some (max x y)
    | x, y => x <|> y
  let earlier (a b : Option Nat) : Option Nat := match a, b with
    | some x, some y => some (min x y)
    | x, y => x <|> y
  let upd (b : BdkTx) : BdkTx :=
    { b with anchors := b.anchors ++ (anchor.filter (!b.anchors.contains ·)).toList
             firstSeen := earlier b.firstSeen seen, lastSeen := later b.lastSeen seen
             lastEvicted := later b.lastEvicted evicted }
  if (v.tx? tx.txid).isSome then
    { v with txs := v.txs.map fun b => if b.tx.txid == tx.txid then upd b else b }
  else { v with txs := v.txs ++ [upd { tx }] }

/-- The height of the local chain's highest block in `c`'s best chain, 0 (the genesis block) if none
(the point of agreement `Emitter::next_block` and `FilterIter` start after). -/
def agreement (v : BdkView) (c : Chain) : Nat :=
  ((v.chain.filter fun h => c.header? h.height == some h).map (·.height)).foldl max 0

/-- The local chain with header `h` connected (`apply_header_connected_to`): unchanged if it holds
`h`, else `h` replaces its headers from `h`'s height up. -/
def connect (v : BdkView) (h : BlockHeader) : BdkView :=
  if v.chain.contains h then v else { v with chain := v.chain.filter (·.height < h.height) ++ [h] }

/-- Whether the local chain ends at `c`'s tip, the genesis block for both when empty. -/
def atTip (v : BdkView) (c : Chain) : Bool :=
  v.tip == c.height && v.chain.find? (·.height == v.tip) == c.header? c.height

end BdkView

/-- Whether block `b` of `c` matches `spks` by its BIP158 filter (`BlockFilter::match_any`): an
output pays one of them, or an input spends an output paying one. -/
def _root_.Rgb.Chain.filterMatches (c : Chain) (b : Block) (spks : List Script) : Bool :=
  b.txs.any fun tx => tx.outputs.any (spks.contains ·.script) ||
    (!tx.isCoinbase && tx.inputs.any fun i => (c.output? i.prevout).any (spks.contains ·.script))

/-- The block a transaction is mined in, as an indexer reports it. -/
def _root_.Rgb.Chain.anchorOf? (c : Chain) (t : Txid) : Option BlockHeader :=
  (c.findMined? t).map (·.2.header)

/-- A script's history (`blockchain.scripthash.get_history`): the transactions of the chain paying
`s` or spending an output that pays it. -/
def _root_.Rgb.Chain.historyOf (c : Chain) (s : Script) : List Tx :=
  c.allTxs.filter fun tx => tx.outputs.any (·.script == s) ||
    tx.inputs.any fun i => (c.output? i.prevout).any (·.script == s)

/-- A full scan of a keychain from index 0 (`full_scan` without a last revealed index): its
scripts in batches of `batch` until `indexerStopGap` in a row have no history, a count Electrum
checks after each script (`batch` 1) and Esplora after each batch; the transactions reported
and the last index with a history. -/
def _root_.Rgb.Chain.fullScan (c : Chain) (spk : Nat → Script) (batch : Nat := 1) :
    List Tx × Option Nat := Id.run do
  let mut txs : List Tx := []
  let mut last : Option Nat := none
  let mut unused := 0
  let outs := (c.allTxs.map (·.outputs.length)).sum
  for i in [0:(outs + 1) * (indexerStopGap + batch)] do
    let h := c.historyOf (spk i)
    if h.isEmpty then unused := unused + 1
    else
      unused := 0
      last := some i
      txs := txs ++ h.filter fun t => !txs.contains t
    if (i + 1) % batch == 0 && unused ≥ indexerStopGap then break
  return (txs, last)

/-- What a sync applies (`apply_update`): the local chain becomes the chain's headers; each
reported transaction gets its block, or is seen at `now` when unconfirmed, with the outputs it
spends (`fetch_prev_txouts`); each expected one an indexer no longer reports for a script is
evicted at `now`. -/
def BdkView.applyFetched (v : BdkView) (c : Chain) (now : Nat) (txs : List Tx)
    (evicted : List Txid := []) : BdkView :=
  let prevs := (txs.filter (!·.isCoinbase)).flatMap fun tx => tx.inputs.filterMap fun i =>
    (c.output? i.prevout).map (i.prevout, ·)
  let floating := prevs.foldl (fun l (o, out) => if l.any (·.1 == o) then l else l ++ [(o, out)])
    v.txouts
  let v := { v with chain := c.blocks.map Block.header, txouts := floating }
  let v := txs.foldl (fun v tx => match c.anchorOf? tx.txid with
    | some h => v.insert tx (anchor := some h)
    | none => v.insert tx (seen := some now)) v
  evicted.foldl (fun v t => match v.tx? t with
    | some b => v.insert b.tx (evicted := some now)
    | none => v) v

end Rgb.Lib
