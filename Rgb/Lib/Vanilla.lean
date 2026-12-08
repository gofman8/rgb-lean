import Rgb.Lib.Sync
import Rgb.Lib.Signing

/-!
# Bitcoin-only operations

`create_utxos` moves bitcoin from the vanilla keychain to new colored outputs
that can hold allocations; `send_btc` pays from the vanilla keychain only;
`drain_to` sweeps everything. Each has a `_begin` that builds the PSBT of the unsigned
transaction (and reserves its inputs unless it is a dry run), an `_end` that takes the signed
PSBT and broadcasts its transaction, and an all-in-one call that runs a dry-run begin, signs and
runs the end. A payment selects its inputs as BDK's default coin selection does: branch and
bound, then a single draw.

Fees use the model's fixed size formula (`Tx.vsizeOf`). Dust limits are those of the output
type; an external script (`Script.other`) not named by its kind gets the P2WPKH limit.
-/

namespace Rgb.Lib

/-- Fee rate check (`check_fee_rate`): at least 1 sat/vB, and `rate * 250` fits `u64`. -/
def checkFeeRate (rate : Nat) : Result Unit :=
  if rate < minFeeRate then .error (.invalidFeeRate "value under minimum 1")
  else if rate * 250 > Bound.u64 then .error (.invalidFeeRate "value overflows")
  else .ok ()

/-- Smallest relayable output value of a script (`minimal_non_dust`); an external script named
by its kind gets that kind's, any other the P2WPKH one. -/
def dustLimit (s : Script) : Nat :=
  match s, s.legacyHash? with
  | .p2tr _, _ => 330
  | .opReturn _, _ => 0
  | .other _, some (true, _) => 540
  | .other _, some (false, _) => 546
  | .other t, none => if t.startsWith "wsh:" || t.startsWith "tr:" then 330 else 294
  | _, _ => 294

/-- `broadcast_tx` through the session's indexer (`IndexerView.broadcast`). -/
def Wallet.broadcastOn (w : Wallet) (world : World) (tx : Tx) : Result Chain := do
  (← w.indexerView world).broadcast world.chain tx

/-- The unique index on reserved outpoints: a transaction's inputs can be reserved unless one is
reserved already, by any operation. -/
def Db.checkReservable (db : Db) (tx : Tx) : Result Unit :=
  if tx.inputs.any fun i => db.reserved.any (·.outpoint == i.prevout) then
    .error (.database reservedTxoTaken)
  else .ok ()

/-- `reserve_vanilla_txos`: the transaction's row, then a reservation per input
(`checkReservable`). -/
def Db.reserveVanilla (db : Db) (tx : Tx) (type : WalletTransactionType) : Result Db := do
  db.checkReservable tx
  let (i, db) := db.fresh
  return { db with walletTransactions := db.walletTransactions ++ [⟨i, tx.txid, type⟩]
                   reserved := db.reserved ++ tx.inputs.map fun inp => ⟨inp.prevout, some i, none⟩ }

/-- `finalize_vanilla_wallet_transaction`: a row of the transaction loses its reservations; without
one, a row of the end's type is added. -/
def Db.finalizeVanilla (db : Db) (txid : Txid) (type : WalletTransactionType) : Db :=
  match db.walletTransactions.find? (·.txid == txid) with
  | some wt => { db with reserved := db.reserved.filter (·.forVanilla != some wt.idx) }
  | none =>
    let (i, d) := db.fresh
    { d with walletTransactions := d.walletTransactions ++ [⟨i, txid, type⟩] }

/-- A UTXO BDK may spend, with its sats. -/
abbrev Coin := Outpoint × Nat

/-- The UTXOs a coin selection spends and its change (`CoinSelectionResult`, `Excess`). -/
structure CoinSelection where
  selected : List Coin
  change : Option Nat
  deriving Repr, DecidableEq

/-- Size of a change output to branch and bound: a P2WPKH one, whatever the change script. -/
def bnbSizeOfChange : Nat := 31

/-- Steps of branch and bound (`BNB_TOTAL_TRIES`). -/
def bnbTotalTries : Nat := 100000

/-- Fee of one input at `feeRate`. -/
def inputFee (feeRate : Nat) : Nat := feeRate * (Tx.vsizeOf 1 0 - Tx.vsizeOf 0 0)

/-- `decide_change`: the excess less the change output's fee, dropped to the fee below the change
script's dust limit. -/
def decideChange (remaining feeRate : Nat) (change : Script) : Option Nat :=
  let v := remaining - feeRate * (Tx.vsizeOf 0 1 - Tx.vsizeOf 0 0)
  if v < dustLimit change then none else some v

/-- Branch and bound (`bnb`) over UTXOs with their effective values, largest first (ties keep their
order, where BDK's unstable sort takes any): depth first, inclusion first, the least sum from
`target` to `target + costOfChange`; an exact match stops the search. -/
def bnb (pool : List (Coin × Int)) (target costOfChange : Int) : Option (List (Coin × Int)) :=
  Id.run do
  let arr := (pool.mergeSort fun a b => a.2 ≥ b.2).toArray
  let mut sel : Array Bool := #[]
  let mut cur : Int := 0
  let mut avail : Int := (arr.toList.map (·.2)).sum
  let mut best : Option (Array Bool × Int) := none
  for _ in [0:bnbTotalTries] do
    let mut back := false
    if cur + avail < target || cur > target + costOfChange then back := true
    else if cur ≥ target then
      back := true
      if best.all (cur < ·.2) then best := some (sel, cur)
      if cur == target then break
    if back then
      while sel.back? == some false do
        sel := sel.pop
        avail := avail + (arr[sel.size]?.map (·.2)).getD 0
      if sel.isEmpty then break
      sel := sel.set! (sel.size - 1) false
      cur := cur - (arr[sel.size - 1]?.map (·.2)).getD 0
    else
      let ev := (arr[sel.size]?.map (·.2)).getD 0
      avail := avail - ev
      sel := sel.push true
      cur := cur + ev
  return best.map fun (b, _) =>
    (arr.toList.zip b.toList).filterMap fun (c, keep) => if keep then some c else none

/-- `SingleRandomDraw` in the order given (BDK shuffles first): UTXOs taken while short of the
target and their own fees. -/
def singleDraw (cands : List Coin) (feeRate target : Nat) (change : Script) :
    Result CoinSelection := Id.run do
  let mut sel : List Coin := []
  let mut amt := 0
  for c in cands do
    if amt < target + inputFee feeRate * sel.length then
      sel := sel ++ [c]
      amt := amt + c.2
    else break
  let needed := target + inputFee feeRate * sel.length
  if amt < needed then return .error (.insufficientBitcoins needed amt)
  return .ok ⟨sel, decideChange (amt - needed) feeRate change⟩

/-- BDK's default coin selection over optional UTXOs: those of positive effective value must reach
`target`, then branch and bound, else the single draw. -/
def coinSelect (cands : List Coin) (feeRate target : Nat) (change : Script) :
    Result CoinSelection := do
  let positive := (cands.map fun c => (c, (c.2 : Int) - inputFee feeRate)).filter (·.2 > 0)
  if (positive.map (·.2)).sum < target then
    throw (.insufficientBitcoins (target + inputFee feeRate * positive.length)
      (positive.map (·.1.2)).sum)
  match bnb positive target (feeRate * bnbSizeOfChange) with
  | some sel =>
    return ⟨sel.map (·.1), decideChange ((sel.map (·.2)).sum - target).toNat feeRate change⟩
  | none => singleDraw cands feeRate target change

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

/-- `create_utxos_begin_impl`: the fee rate, then a vanilla fast sync unless skipped, how many
colored outputs to make (each address taken, from the hub for a multisig wallet, before the
transaction is built) and the PSBT of the unsigned transaction spending every vanilla UTXO BDK
lists that no pending vanilla transaction reserves, immature coinbase outputs too (`add_utxos`,
`manually_selected_only`); the change address is taken when there is change or with vanilla
reuse. Unless a dry run, its inputs are reserved and a backup becomes required. -/
def createUtxosBeginImpl (w : Wallet) (upTo : Bool) (num : Option Nat := none)
    (size : Option Nat := none) (feeRate : Nat) (dryRun : Bool := false)
    (skipSync : Bool := false) : Net (Wallet × Psbt) := do
  let world ← get
  checkFeeRate feeRate
  let w ← if skipSync then pure w else w.fastSyncVanilla world
  let mut n := num.getD utxoNum
  if upTo then
    let free := (w.availableAllocations w.db.reservedColored (now := some world.now)).length
    if free ≥ n then throw .allocationsAlreadyAvailable
    n := n - free
  let inputs := (w.localUnspents.filter fun u => u.keychain == .internal &&
    !w.db.reservedVanilla.contains u.outpoint).map fun u => (u.outpoint, u.txout.value.toNat)
  let usable := (inputs.map (·.2)).sum
  let sz := size.getD utxoSize
  if sz == 0 then throw .invalidAmountZero
  let k := min n (min (usable / sz) 255)
  let mut w := w
  let mut addrs : List Script := []
  for _ in List.range k do
    let (a, w') ← w.coloredOutputAddressN
    addrs := addrs ++ [a]
    w := w'
  let (chg, wChg) := w.vanillaChange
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
  if tx.outputs.length > count || w.data.addressReuseVanilla then w := wChg
  if !dryRun then
    w := { w with db := ← w.db.reserveVanilla tx .createUtxos }
    w := w.updateBackupInfo world.now
  return (w, w.psbtOf tx)

/-- `create_utxos_begin`: online, then `createUtxosBeginImpl`. -/
def createUtxosBegin (w : Wallet) (world : World) (o : Online) (upTo : Bool)
    (num : Option Nat := none) (size : Option Nat := none) (feeRate : Nat)
    (dryRun : Bool := false) (skipSync : Bool := false) : Result (Wallet × Psbt) := do
  w.checkOnline o
  ((w.createUtxosBeginImpl upTo num size feeRate dryRun skipSync).exec world).1

/-- `check_vanilla_end`: the transaction of an RGB operation (it has a transfer directory) or of a
vanilla row of another type is refused. -/
def checkVanillaEnd (w : Wallet) (txid : Txid) (type : WalletTransactionType) : Result Unit := do
  if w.pending.any (·.txid == txid) then throw (.wrongOperation (toString txid))
  if let some wt := w.db.walletTransactions.find? (·.txid == txid) then
    if wt.type != type then throw (.wrongOperation (toString txid))

/-- End a vanilla operation with its signed PSBT (`create_utxos_end_impl`, `send_btc_end_impl`,
`drain_to_end_impl`): `checkVanillaEnd`, finalize its row, register the colored outputs of a
`create_utxos` (not taken for the payment of a witness receive), extract the signed transaction
(`broadcast_psbt`), broadcast it (`broadcastOn`) and apply it (`afterBroadcast`); a backup becomes
required. Finalizing and registering cannot fail, so the order rgb-lib gives each end leaves the
same result. Returns the colored outputs BDK lists for the transaction. -/
def vanillaEndImpl (w : Wallet) (world : World) (p : Psbt) (type : WalletTransactionType) :
    Result (Wallet × World × Nat) := do
  let txid := p.tx.txid
  w.checkVanillaEnd txid type
  let mut db := w.db.finalizeVanilla txid type
  let colored := p.tx.outputs.zipIdx.filter fun (o, _) =>
    type == .createUtxos && w.isColored o.script
  for (o, i) in colored do
    db := (db.setTxo (p.tx.outpoint i) o.value.toNat (exists_ := false)).2
  let tx ← extractSigned p
  let chain ← w.broadcastOn world tx
  let w := { w with db }.afterBroadcast tx world.now
  let made := w.localUnspents.filter fun u => u.outpoint.txid == txid && u.keychain == .external
  return (w.updateBackupInfo world.now, { world with chain }, made.length)

/-- An end as an API call (`create_utxos_end`, `send_btc_end`, `drain_to_end`): online, the PSBT
read (`readPsbt`), then `vanillaEndImpl`. -/
def vanillaEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt)
    (type : WalletTransactionType) : Result (Wallet × World × Nat) := do
  w.checkOnline o
  w.vanillaEndImpl world (← readPsbt psbt) type

/-- The signing of an all-in-one call (`sign_psbt_impl` with no options): BDK's error is
internal. -/
def signAll (w : Wallet) (p : Psbt) : Result Psbt :=
  (w.signPsbtImpl p {}).mapError (.internal s!"Error from bdk signing: {·}")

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

/-- `create_utxos_end`: the colored outputs made. -/
def createUtxosEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × Nat) := w.vanillaEnd world o psbt .createUtxos

/-- `create_utxos`: a wallet that can sign, online; a dry-run begin, signed, then the end. -/
def createUtxos (w : Wallet) (world : World) (o : Online) (upTo : Bool) (num : Option Nat := none)
    (size : Option Nat := none) (feeRate : Nat := 1) (skipSync : Bool := false) :
    Result (Wallet × World × Nat) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  let (w, p) ← w.createUtxosBegin world o upTo num size feeRate (dryRun := true) skipSync
  w.vanillaEndImpl world (← w.signAll p) .createUtxos

/-- `send_btc_begin_impl`: the fee rate, a vanilla fast sync unless skipped, the address (one of the
wallet's network), a recipient at its dust limit or above, then BDK's coin selection over the
`selectable` vanilla UTXOs that no DB TXO or reservation holds (colored UTXOs, those the DB does
not know yet too, stay out). The recipient comes first and the change last; the change address is
taken when there is change or with vanilla reuse. Unless a dry run, the inputs are reserved. -/
def sendBtcBeginImpl (w : Wallet) (world : World) (address : String) (amount feeRate : Nat)
    (dryRun : Bool) (skipSync : Bool := false) : Result (Wallet × Tx) := do
  checkFeeRate feeRate
  let w ← if skipSync then pure w else w.fastSyncVanilla world
  let script ← parseAddressStr address w.data.bitcoinNetwork
  let unspendable := w.db.txos.map (·.outpoint)
  let cands := w.selectableVanilla.filter (!unspendable.contains ·.1)
  let (chg, wChg) := w.vanillaAddress
  if amount < dustLimit script then throw .outputBelowDustLimit
  let cs ← coinSelect cands feeRate (amount + feeRate * Tx.vsizeOf 0 1) chg
  let change := (cs.change.map fun v => (⟨v.toUInt64, chg⟩ : TxOut)).toList
  let tx := mkTx (cs.selected.map (·.1)) (⟨amount.toUInt64, script⟩ :: change)
  let w := if cs.change.isSome || w.data.addressReuseVanilla then wChg else w
  if dryRun then return (w, tx)
  return ({ w with db := ← w.db.reserveVanilla tx .sendBtc }, tx)

/-- `send_btc_begin`: online, then `sendBtcBeginImpl`; a backup becomes required unless a dry
run. Gives the PSBT. -/
def sendBtcBegin (w : Wallet) (world : World) (o : Online) (address : String)
    (amount feeRate : Nat) (dryRun : Bool := false) (skipSync : Bool := false) :
    Result (Wallet × Psbt) := do
  w.checkOnline o
  let (w, tx) ← w.sendBtcBeginImpl world address amount feeRate dryRun skipSync
  return (if dryRun then w else w.updateBackupInfo world.now, w.psbtOf tx)

/-- `send_btc_end`: the TXID. -/
def sendBtcEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × Txid) := do
  w.checkOnline o
  let p ← readPsbt psbt
  let (w, world, _) ← w.vanillaEndImpl world p .sendBtc
  return (w, world, p.tx.txid)

/-- `send_btc`: a wallet that can sign, online; a dry-run begin, signed, then the end. -/
def sendBtc (w : Wallet) (world : World) (o : Online) (address : String) (amount feeRate : Nat)
    (skipSync : Bool := false) : Result (Wallet × World × Txid) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  let (w, tx) ← w.sendBtcBeginImpl world address amount feeRate (dryRun := true) skipSync
  let (w, world, _) ← w.vanillaEndImpl world (← w.signAll (w.psbtOf tx)) .sendBtc
  return (w, world, tx.txid)

/-- `drain_to_begin_impl`: the fee rate, a colored then a vanilla fast sync, the address (one of the
wallet's network), then a sweep of every `selectable` UTXO BDK lists to it, reserved ones too;
colored UTXOs are spent, so their allocations are lost. BDK's coin selection refuses inputs that
do not pay the fee without the output (needing that fee), then an output below dust once its own
fee is paid (needing the dust limit, with what is left after the whole fee available). Unless a dry
run, the inputs are reserved: the reservation index refuses one reserved already. -/
def drainToBeginImpl (w : Wallet) (world : World) (address : String) (feeRate : Nat)
    (dryRun : Bool) : Result (Wallet × Tx) := do
  checkFeeRate feeRate
  let w ← (← w.fastSyncColored world).fastSyncVanilla world
  let script ← parseAddressStr address w.data.bitcoinNetwork
  let inputs := (w.localUnspents.filter w.selectable).map fun u =>
    (u.outpoint, u.txout.value.toNat)
  let total := (inputs.map (·.2)).sum
  let feeNoOutput := feeRate * Tx.vsizeOf inputs.length 0
  if total < feeNoOutput then throw (.insufficientBitcoins feeNoOutput total)
  let fee := feeRate * Tx.vsizeOf inputs.length 1
  if total - fee < dustLimit script then
    throw (.insufficientBitcoins (dustLimit script) (total - fee))
  let tx := mkTx (inputs.map (·.1)) [⟨(total - fee).toUInt64, script⟩]
  if dryRun then return (w, tx)
  return ({ w with db := ← w.db.reserveVanilla tx .drain }, tx)

/-- `drain_to_begin`: online, then `drainToBeginImpl`; a backup becomes required unless a dry
run. Gives the PSBT. -/
def drainToBegin (w : Wallet) (world : World) (o : Online) (address : String) (feeRate : Nat)
    (dryRun : Bool := false) : Result (Wallet × Psbt) := do
  w.checkOnline o
  let (w, tx) ← w.drainToBeginImpl world address feeRate dryRun
  return (if dryRun then w else w.updateBackupInfo world.now, w.psbtOf tx)

/-- `drain_to_end`: the TXID. -/
def drainToEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × Txid) := do
  w.checkOnline o
  let p ← readPsbt psbt
  let (w, world, _) ← w.vanillaEndImpl world p .drain
  return (w, world, p.tx.txid)

/-- `drain_to`: a wallet that can sign, online; a dry-run begin, signed, then the end. -/
def drainTo (w : Wallet) (world : World) (o : Online) (address : String) (feeRate : Nat) :
    Result (Wallet × World × Txid) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  let (w, tx) ← w.drainToBeginImpl world address feeRate (dryRun := true)
  let (w, world, _) ← w.vanillaEndImpl world (← w.signAll (w.psbtOf tx)) .drain
  return (w, world, tx.txid)

end Wallet

end Rgb.Lib
