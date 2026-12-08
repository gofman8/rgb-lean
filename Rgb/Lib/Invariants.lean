import Rgb.Lib.Send
import Rgb.Lib.StateMachine

/-!
# Wallet invariants

Rules rgb-lib's database and code rely on, as checks of a wallet (`Wallet.broken`): the keys and
references of its tables, as its migrations declare them; the status machine of its batch
transfers, through the log of their status changes; the reservations of pending operations; the
slots of its UTXOs (`process_received_consignment`, `ChangeSlots`); the sums of its balances
(`get_asset_balance`, which panics where they fail); the stash state behind its settled
allocations. Of a world: the consignments its wallets sent validate as their receivers check them.
Every scenario file checks every wallet and world it names (`Rgb.Examples.States`).
-/

namespace Rgb.Lib

/-- No two elements of `l` share a key. -/
def uniqueKeys {α β : Type} [BEq β] (key : α → β) (l : List α) : Bool :=
  let ks := l.map key
  ks.eraseDups.length == ks.length

/-- The status changes logged for one batch follow each other. -/
def chained : List StatusChange → Bool
  | e :: f :: rest => f.src == some e.dst && chained (f :: rest)
  | _ => true

namespace Db

/-- Row indices and `UNIQUE` columns repeat no value, and each index is below the counter that
numbers its table, so a fresh index is new. -/
def keysOk (d : Db) : Bool :=
  uniqueKeys (·.idx) d.txos && uniqueKeys (·.outpoint) d.txos &&
  uniqueKeys (·.idx) d.batchTransfers && uniqueKeys (·.idx) d.assetTransfers &&
  uniqueKeys (·.idx) d.transfers && uniqueKeys (·.idx) d.colorings &&
  uniqueKeys (·.idx) d.assets && uniqueKeys (·.id) d.assets &&
  uniqueKeys (·.idx) d.media && uniqueKeys (·.digest) d.media &&
  uniqueKeys (·.idx) d.tokens && uniqueKeys (·.idx) d.tokenMedias &&
  uniqueKeys (·.idx) d.walletTransactions && uniqueKeys (·.idx) d.invoices &&
  uniqueKeys (·.outpoint) d.reserved && uniqueKeys (fun s => s) d.pendingWitnessScripts &&
  uniqueKeys (fun e => (e.transferIdx, e.endpoint, e.kind)) d.endpoints &&
  (d.txos.map (·.idx) ++ d.assetTransfers.map (·.idx) ++ d.transfers.map (·.idx) ++
    d.colorings.map (·.idx) ++ d.assets.map (·.idx) ++ d.walletTransactions.map (·.idx) ++
    d.invoices.map (·.idx)).all (· < d.next) &&
  d.batchTransfers.all (·.idx < d.nextBatch) && d.media.all (·.idx ≤ d.media.length) &&
  d.tokens.all (·.idx ≤ d.tokens.length) && d.tokenMedias.all (·.idx ≤ d.tokenMedias.length)

/-- Foreign keys: every row names rows that exist. -/
def referencesOk (d : Db) : Bool :=
  let batches := d.batchTransfers.map (·.idx)
  let assetTransfers := d.assetTransfers.map (·.idx)
  let transfers := d.transfers.map (·.idx)
  d.assetTransfers.all (fun a => batches.contains a.batchTransferIdx &&
    a.assetId.all fun id => d.assets.any (·.id == id)) &&
  d.transfers.all (fun t => assetTransfers.contains t.assetTransferIdx &&
    t.invoiceIdx.all fun i => d.invoices.any (·.idx == i)) &&
  d.colorings.all (fun c => assetTransfers.contains c.assetTransferIdx &&
    d.txos.any (·.idx == c.txoIdx)) &&
  d.endpoints.all (fun e => transfers.contains e.transferIdx) &&
  d.reserved.all (fun r => r.forColored.all batches.contains &&
    r.forVanilla.all fun i => d.walletTransactions.any (·.idx == i)) &&
  d.assets.all (fun a => a.mediaIdx.all fun i => d.media.any (·.idx == i)) &&
  d.tokens.all (fun t => d.assets.any (·.idx == t.assetIdx)) &&
  d.tokenMedias.all fun m =>
    d.tokens.any (·.idx == m.tokenIdx) && d.media.any (·.idx == m.mediaIdx)

/-- Every logged status change is an edge of the status machine; the changes of each batch follow
each other and end at its status, or at `failed` for a batch deleted since. -/
def statusLogOk (d : Db) : Bool :=
  d.statusLog.all (fun e => canStep e.incoming e.src e.dst) &&
  (d.statusLog.map (·.batch)).eraseDups.all fun i =>
    let es := d.statusLog.filter (·.batch == i)
    chained es && match d.batch? i, es.getLast? with
      | some b, some e => e.dst == b.status && es.all (·.incoming == b.incoming)
      | none, some e => e.dst == .failed
      | _, none => true

/-- An incoming batch has one asset transfer, which has one transfer: `get_incoming_transfer` takes
the first of each. -/
def incomingShapeOk (d : Db) : Bool :=
  (d.batchTransfers.filter (·.incoming)).all fun b => match d.assetTransfersOf b.idx with
    | [a] => (d.transfersOf a.idx).length == 1
    | _ => false

/-- A reservation is for one vanilla or one colored operation (the `reserved_txo` check); a colored
one's operation is outgoing and pending, begun or waiting for its counterparty: its broadcast and
its failure release it. -/
def reservationsOk (d : Db) : Bool :=
  d.reserved.all fun r => match r.forVanilla, r.forColored with
    | some _, none => true
    | none, some bi => (d.batch? bi).any fun b =>
      !b.incoming && (b.status == .initiated || b.status == .waitingCounterparty)
    | _, _ => false

/-- The asset of an asset transfer. -/
def assetOf? (d : Db) (ati : Nat) : Option String :=
  (d.assetTransfers.find? (·.idx == ati)).bind (·.assetId)

/-- An unspent TXO's allocations of transfers that did not fail and its unpaid blind receives take
at most `maxAllocations` slots; of each asset it holds at most `maxUtxoAssetAllocations`
allocations, `u64::MAX` in amount and one mint right (`process_received_consignment`). -/
def utxoSlotsOk (d : Db) (maxAllocations : Nat) : Bool :=
  (d.txos.filter (!·.spent)).all fun t =>
    let held := d.colorings.filter fun c => c.txoIdx == t.idx && c.type.isIncoming &&
      (d.batchOfAssetTransfer? c.assetTransferIdx).any (·.status != .failed)
    let assets := (held.filterMap fun c => d.assetOf? c.assetTransferIdx).eraseDups
    held.length + (d.unpaidInvoices t.outpoint).length ≤ maxAllocations &&
    assets.all fun id =>
      let mine := held.filter fun c => d.assetOf? c.assetTransferIdx == some id
      mine.length ≤ maxUtxoAssetAllocations &&
      (mine.map (·.assignment.mainAmount)).sum ≤ Bound.u64 &&
      (mine.filter (·.assignment == .mintRight)).length ≤ 1

end Db

namespace Wallet

/-- For every asset, pending outgoing amounts stay within the settled and pending incoming ones,
and the unspendable within the settled (`get_asset_balance` panics otherwise). -/
def balancesOk (w : Wallet) : Bool :=
  (w.db.assets.map (·.id) ++ w.db.assetTransfers.filterMap (·.assetId)).eraseDups.all fun id =>
    let s := w.balanceSums id
    s.pendingOutgoing ≤ s.settled + s.pendingIncoming && s.unspendable ≤ s.settled

/-- The states of valid operations of a contract the stash holds at an outpoint, those whose
witness it archived included: `upsert_witness` and `update_witnesses` archive a witness and leave
the database's allocations as they were. -/
def stashHeldAt (w : Wallet) (cid : ContractId) (outpoint : Outpoint) : List Assignment :=
  (w.stock.allocs.filter fun r => r.contractId == cid && !w.stock.invalidOps.contains r.opout.op)
    |>.flatMap fun r =>
      let txids := match r.sealTxid, r.bundleId with
        | some t, _ => [t]
        | none, some b => w.stock.witnessIdsOf b
        | none, none => []
      (txids.filter fun t => (⟨t, r.vout⟩ : Outpoint) == outpoint).map fun _ =>
        assignmentOf r.opout r.state

/-- Each settled allocation on an unspent TXO is state of its contract the stash holds at the
TXO's outpoint, as many times as the database holds it. -/
def stashBackedOk (w : Wallet) : Bool :=
  (w.db.txos.filter (!·.spent)).all fun t =>
    let settled := (w.db.allocationsOn t).filter fun a => a.incoming && a.status == .settled
    settled.all fun a => match a.assetId.bind w.contractIdOf? with
      | none => false
      | some cid =>
        (settled.filter fun b => b.assetId == a.assetId && b.assignment == a.assignment).length ≤
          ((w.stashHeldAt cid t.outpoint).filter (· == a.assignment)).length

/-- The invariants a wallet breaks, by name. -/
def broken (w : Wallet) : List String :=
  [("keys", w.db.keysOk), ("references", w.db.referencesOk), ("statusLog", w.db.statusLogOk),
   ("incomingShape", w.db.incomingShapeOk), ("reservations", w.db.reservationsOk),
   ("utxoSlots", w.db.utxoSlotsOk w.data.maxAllocationsPerUtxo), ("balances", w.balancesOk),
   ("stashBacked", w.stashBackedOk)].filterMap fun (n, ok) => if ok then none else some n

end Wallet

/-- The consignments the operations of the world's wallets wrote that a receive's validation
refuses: phase 1 for the schema their genesis names, then phase 2 against the world's chain on
the genesis's network with the operation's own witness taken from the consignment
(`offchainResolver`); by wallet directory, operation and asset. -/
def World.refusedSent (world : World) : List (String × Txid × String) :=
  world.files.flatMap fun (dir, f) => f.sent.flatMap fun (txid, cs) => cs.filterMap fun (a, c) =>
    let net := c.genesis.chainNet
    let valid := match AssetSchema.ofSchemaId? c.genesis.schemaId with
      | none => false
      | some s => match c.validatePending true s.rules { chainNet := net } with
        | .error _ => false
        | .ok p => (NoWallet.resolveWitnesses p
            (NoWallet.offchainResolver c (some txid) (world.chain.resolver net))).isOk
    if valid then none else some (dir, txid, a)

end Rgb.Lib
