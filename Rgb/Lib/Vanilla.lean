import Rgb.Lib.Wallet

/-!
# Bitcoin-only operations

`create_utxos` moves bitcoin from the vanilla keychain to new colored outputs
that can hold allocations; `send_btc` pays from the vanilla keychain only;
`drain_to` sweeps everything. Each has a `_begin` that builds the unsigned
transaction (and reserves its inputs unless it is a dry run) and an `_end` that
broadcasts the signed one.

Fees use the model's fixed size formula (`Tx.vsizeOf`). Dust limits are those of the output
type; an external address (`Script.other`) gets the P2WPKH limit, as the model keeps no address
type for it.
-/

namespace Rgb.Lib

/-- Fee rate check (`check_fee_rate`): at least 1 sat/vB, and `rate * 250` fits `u64`. -/
def checkFeeRate (rate : Nat) : Result Unit :=
  if rate < minFeeRate then .error (.invalidFeeRate "value under minimum 1")
  else if rate * 250 > Bound.u64 then .error (.invalidFeeRate "value overflows")
  else .ok ()

/-- Smallest relayable output value of a script; the P2WPKH one for an external address. -/
def dustLimit : Script → Nat
  | .p2tr _ => 330
  | .opReturn _ => 0
  | _ => 294

/-- Map a chain refusal to the wallet error (`FailedBroadcast`). -/
def broadcastError (e : BroadcastError) : Error := .failedBroadcast (reprStr e)

/-- `broadcast_tx` through the indexer's node: a fee rate it refuses gives `minFeeNotMet` or
`maxFeeExceeded`, as rgb-lib reads a bitcoind or electrum indexer's refusals; another refusal
counts as a broadcast when the chain knows the transaction. -/
def broadcastOn (c : Chain) (tx : Tx) : Result Chain :=
  match c.sendRaw tx with
  | .ok c' => .ok c'
  | .error (.minFeeNotMet ..) => .error (.minFeeNotMet (toString tx.txid))
  | .error (.maxFeeExceeded ..) => .error (.maxFeeExceeded (toString tx.txid))
  | .error e => if (c.findTx? tx.txid).isSome then .ok c else .error (broadcastError e)

/-- After a broadcast: the transaction's inputs are spent, its outputs exist. -/
def Db.markBroadcast (db : Db) (tx : Tx) : Db :=
  let upd (t : DbTxo) : DbTxo :=
    if tx.spends t.outpoint then { t with spent := true }
    else if t.outpoint.txid == tx.txid then { t with exists_ := true } else t
  { db with txos := db.txos.map upd
            reserved := db.reserved.filter fun r => !(r.forColored.isSome && tx.spends r.outpoint) }

namespace Wallet

/-- Build a transaction spending `inputs` to `outputs`, with change to `change`
when above dust (`InsufficientBitcoins` when the inputs cannot pay outputs and fee). -/
def buildTx (inputs : List (Outpoint × Nat)) (outputs : List TxOut) (change : Script) (feeRate : Nat) :
    Result Tx := do
  for o in outputs do
    if o.value.toNat < dustLimit o.script then throw .outputBelowDustLimit
  let available := (inputs.map (·.2)).sum
  let feeNoChange := feeRate * Tx.vsizeOf inputs.length outputs.length
  let needed := (outputs.map (·.value.toNat)).sum + feeNoChange
  if available < needed then throw (.insufficientBitcoins needed available)
  let feeWithChange := feeRate * Tx.vsizeOf inputs.length (outputs.length + 1)
  let rest := available - (outputs.map (·.value.toNat)).sum
  let outs := if rest ≥ feeWithChange + dustLimit change then outputs ++ [⟨(rest - feeWithChange).toUInt64, change⟩]
    else outputs
  return mkTx (inputs.map (·.1)) outs

/-- Vanilla change address: #0 with vanilla reuse, else the next one. -/
def vanillaChange (w : Wallet) : Script × Wallet := w.vanillaAddress

/-- `create_utxos_begin`: online, then how many colored outputs to make and the unsigned
transaction; unless a dry run, its inputs are reserved and a backup becomes required. -/
def createUtxosBegin (w : Wallet) (world : World) (o : Online) (upTo : Bool)
    (num : Option Nat := none) (size : Option Nat := none) (feeRate : Nat)
    (dryRun : Bool := false) : Result (Wallet × Tx) := do
  w.checkOnline o
  checkFeeRate feeRate
  let mut n := num.getD utxoNum
  if upTo then
    let free := (w.availableAllocations w.db.reservedColored (now := some world.now)).length
    if free ≥ n then throw .allocationsAlreadyAvailable
    n := n - free
  let inputs := (w.vanillaUtxos world.chain).filter fun (o, _) => !w.db.reservedVanilla.contains o
  let usable := (inputs.map (·.2)).sum
  let sz := size.getD utxoSize
  if sz == 0 then throw .invalidAmountZero
  let k := min n (min (usable / sz) 255)
  let mut w := w
  let mut addrs : List Script := []
  for _ in List.range k do
    let (a, w') := w.coloredOutputAddress
    addrs := addrs ++ [a]
    w := w'
  let (chg, w1) := w.vanillaChange
  w := w1
  -- drop one output at a time until the transaction is affordable
  let mut result : Option Tx := none
  let mut lastErr : Error := .insufficientBitcoins (sz * n + 1000) 0
  let mut count := addrs.length
  while count > 0 && result.isNone do
    match buildTx inputs ((addrs.take count).map (⟨sz.toUInt64, ·⟩)) chg feeRate with
    | .ok tx => result := some tx
    | .error .outputBelowDustLimit => throw .outputBelowDustLimit
    | .error e => lastErr := e; count := count - 1
  let some tx := result | throw lastErr
  if !dryRun then
    let (i, db) := w.db.fresh
    w := { w with db := { db with
      walletTransactions := db.walletTransactions ++ [⟨i, tx.txid, .createUtxos⟩]
      reserved := db.reserved ++ tx.inputs.map fun inp => ⟨inp.prevout, some i, none⟩ } }
    w := w.updateBackupInfo world.now
  return (w, tx)

/-- End a vanilla operation (`create_utxos_end`, `send_btc_end`, `drain_to_end`): online, then
drop its reservations, register colored outputs, broadcast (`broadcastOn`), mark the spent
colored inputs; a backup becomes required. Returns the colored outputs made. -/
def vanillaEnd (w : Wallet) (world : World) (o : Online) (tx : Tx)
    (type : WalletTransactionType) : Result (Wallet × World × Nat) := do
  w.checkOnline o
  let txid := tx.txid
  if w.pending.any (·.txid == txid) then throw (.wrongOperation (toString txid))
  if let some wt := w.db.walletTransactions.find? (·.txid == txid) then
    if wt.type != type then throw (.wrongOperation (toString txid))
  let mut db := w.db
  match db.walletTransactions.find? (·.txid == txid) with
  | some wt => db := { db with reserved := db.reserved.filter (·.forVanilla != some wt.idx) }
  | none =>
    let (i, d) := db.fresh
    db := { d with walletTransactions := d.walletTransactions ++ [⟨i, txid, type⟩] }
  let colored := tx.outputs.zipIdx.filter fun (o, _) => w.isColored o.script
  for (o, i) in colored do
    db := (db.setTxo (tx.outpoint i) o.value.toNat (exists_ := false)).2
  let chain ← broadcastOn world.chain tx
  db := db.markBroadcast tx
  return ({ w with db }.updateBackupInfo world.now, { world with chain }, colored.length)

/-- Vanilla transactions begun and not ended: they still reserve their inputs
(`list_pending_vanilla_txs`). -/
def listPendingVanillaTxs (w : Wallet) : List (Txid × WalletTransactionType) :=
  (w.db.walletTransactions.filter fun wt => w.db.reserved.any (·.forVanilla == some wt.idx)).map
    fun wt => (wt.txid, wt.type)

/-- Release the inputs of a pending vanilla transaction (`abort_pending_vanilla_tx`) at `now`;
a backup becomes required. -/
def abortPendingVanillaTx (w : Wallet) (txid : Txid) (now : Nat) : Result Wallet := do
  let some wt := w.db.walletTransactions.find? (·.txid == txid) | throw .cannotAbortPendingVanillaTx
  if !(w.db.reserved.any (·.forVanilla == some wt.idx)) then throw .cannotAbortPendingVanillaTx
  let w := { w with db := { w.db with
    walletTransactions := w.db.walletTransactions.filter (·.idx != wt.idx)
    reserved := w.db.reserved.filter (·.forVanilla != some wt.idx) } }
  return w.updateBackupInfo now

/-- `create_utxos`: begin, sign, end. A watch-only wallet cannot sign. -/
def createUtxos (w : Wallet) (world : World) (o : Online) (upTo : Bool) (num : Option Nat := none)
    (size : Option Nat := none) (feeRate : Nat := 1) : Result (Wallet × World × Nat) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  let (w, tx) ← w.createUtxosBegin world o upTo num size feeRate (dryRun := true)
  w.vanillaEnd world o tx .createUtxos

/-- `send_btc`: pay `amount` sats to `script` from the vanilla keychain only: colored UTXOs stay
out of its inputs, those the DB does not know yet too (a witness output before its receive is
refreshed may carry allocations). -/
def sendBtc (w : Wallet) (world : World) (o : Online) (script : Script) (amount feeRate : Nat) :
    Result (Wallet × World × Txid) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  checkFeeRate feeRate
  let inputs := (w.vanillaUtxos world.chain).filter fun (op, _) => !w.db.reservedVanilla.contains op
  let (chg, w) := w.vanillaChange
  let tx ← buildTx inputs [⟨amount.toUInt64, script⟩] chg feeRate
  let (w, world, _) ← w.vanillaEnd world o tx .sendBtc
  return (w, world, tx.txid)

/-- `drain_to`: sweep every UTXO of both keychains to `script`; colored UTXOs are spent too, so
their allocations are lost. BDK's coin selection refuses inputs that do not pay the fee without
the output (needing that fee), then an output below dust once its own fee is paid (needing the
dust limit, with what is left after the whole fee available). -/
def drainTo (w : Wallet) (world : World) (o : Online) (script : Script) (feeRate : Nat) :
    Result (Wallet × World × Txid) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  checkFeeRate feeRate
  let inputs := w.vanillaUtxos world.chain ++
    ((w.db.txos.filter fun t => !t.spent && world.chain.isUnspent t.outpoint).map fun t => (t.outpoint, t.btcAmount))
  let total := (inputs.map (·.2)).sum
  let feeNoOutput := feeRate * Tx.vsizeOf inputs.length 0
  if total < feeNoOutput then throw (.insufficientBitcoins feeNoOutput total)
  let fee := feeRate * Tx.vsizeOf inputs.length 1
  if total - fee < dustLimit script then
    throw (.insufficientBitcoins (dustLimit script) (total - fee))
  let tx := mkTx (inputs.map (·.1)) [⟨(total - fee).toUInt64, script⟩]
  let (w, world, _) ← w.vanillaEnd world o tx .drain
  return (w, world, tx.txid)

end Wallet

end Rgb.Lib
