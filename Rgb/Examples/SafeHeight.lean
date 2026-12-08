import Rgb.Examples.Transfer

/-!
# Safe height, listings and the consistency check

Carol accepts payments with zero confirmations, so she can spend an asset whose
transfer is still in the mempool. When she pays Bob, who asks for one
confirmation, Bob's validation finds unconfirmed history: his receive waits in
`waitingSafeHeight` until that history is mined.
-/

namespace Rgb.Examples.SafeHeightScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario

/-- Carol: funded, online, five colored UTXOs. -/
def carol0 : Wallet := (Wallet.create dataOf (keysOf "carol")).toOption.get!
def carolFund : String × Wallet := carol0.getAddress world2.now
def wC : World := { world2 with chain := (world2.chain.fund (scriptOf carolFund.1) 50000 21).1 }
def carolOn : Wallet × Online × Result Unit := carolFund.2.goOnline wC
def carolO : Online := carolOn.2.1
def carolUtxos : Wallet × World × Nat := (carolOn.1.createUtxos wC carolO false).toOption.get!
def wC1 : World := { carolUtxos.2.1 with chain := carolUtxos.2.1.chain.mine }

/-- Alice donates 300 to Carol, who settles with zero confirmations. -/
def carolRecv : Wallet × ReceiveData :=
  received (carolUtxos.1.blindReceive wC1 none (.fungible 300) (wC1.now + 86400)
    (minConfirmations := 0))
def aliceOnC : Wallet × Online × Result Unit := alice5.goOnline wC1
def toCarol : Wallet × SendBeginResult :=
  (aliceOnC.1.sendBegin wC1 aliceOnC.2.1 [(usdt, [{ recipientId := carolRecv.2.recipientId, assignment := .fungible 300 }])]
    true 1 1 (wC1.now + 3600)).toOption.get!
def toCarolEnd : Wallet × World × OperationResult :=
  (toCarol.1.sendEnd wC1 aliceOnC.2.1 (toCarol.1.signed toCarol.2.psbt)).toOption.get!
def wC2 : World := toCarolEnd.2.1
def carolGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  (carolRecv.1.provideOutOfBandConsignment (handOver wC2 (sentOf toCarolEnd)) carolO
    oobPath).toOption.get!
def carolSettled : Wallet := (carolGot.1.refresh wC2 carolO).toOption.get!.1

-- with zero confirmations a transaction in the mempool settles
#guard wC2.chain.confirmations toCarol.2.txid == 0
#guard carolSettled.assetBalance usdt == .ok ⟨300, 300, 300⟩

/-- Carol pays 100 to Bob, who asks for one confirmation. -/
def bobRecv : Wallet × ReceiveData :=
  received (bob1.blindReceive wC2 none (.fungible 100) (wC2.now + 86400) (minConfirmations := 1))
def toBob : Wallet × SendBeginResult :=
  (carolSettled.sendBegin wC2 carolO [(usdt, [{ recipientId := bobRecv.2.recipientId, assignment := .fungible 100 }])]
    true 1 1 (wC2.now + 3600)).toOption.get!
def toBobEnd : Wallet × World × OperationResult :=
  (toBob.1.sendEnd wC2 carolO (toBob.1.signed toBob.2.psbt)).toOption.get!
def wC3 : World := toBobEnd.2.1
def bobGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  (bobRecv.1.provideOutOfBandConsignment (handOver wC3 (sentOf toBobEnd)) bobO
    oobPath).toOption.get!

-- the consignment carries Alice's unconfirmed transfer to Carol: unsafe history
#guard (sentOf toBobEnd).bundles.length == 2
#guard bobGot.2.2 == [(bobRecv.2.batchTransferIdx, ⟨some .waitingSafeHeight, none⟩)]
-- refresh changes nothing while the history is unconfirmed, and reports no failure
#guard ((bobGot.1.refresh wC3 bobO).toOption.get!.2.2.lookup bobRecv.2.batchTransferIdx)
  == some ⟨none, none⟩
-- the tip and the heights of the unsafe history come from the session's indexer
#guard (bobGot.1.refresh (wC3.dropIndexer defaultIndexerUrl) bobO).map (·.2.2)
  == .ok [(bobRecv.2.batchTransferIdx, ⟨none, some indexerGone⟩)]
/-- The status of Bob's receive after `fail_transfers` at time `t`, with its index or without. -/
def failedAt (t : Nat) (withIndex : Bool) : Option TransferStatus :=
  let idx := bobRecv.2.batchTransferIdx
  let r := bobGot.1.failTransfers (wC3.setTime t) bobO (if withIndex then some idx else none)
  statusOf r.1 idx
-- `fail_transfers` fails it at any time with its index, without one once it expired
#guard failedAt wC3.now true == some .failed && failedAt wC3.now false == some .waitingSafeHeight &&
  failedAt (wC2.now + 86400 + 1) false == some .failed
-- one block confirms both transactions: the history is safe, the payment confirmed
def wC4 : World := { wC3 with chain := wC3.chain.mine }
def bobSafe : Wallet := (bobGot.1.refresh wC4 bobO).toOption.get!.1
def bobDone : Wallet := (bobSafe.refresh wC4 bobO).toOption.get!.1
#guard (bobSafe.db.batch? bobRecv.2.batchTransferIdx).map (·.status) == some .waitingConfirmations
#guard (bobDone.db.batch? bobRecv.2.batchTransferIdx).map (·.status) == some .settled
#guard bobDone.assetBalance usdt == .ok ⟨100, 100, 100⟩
-- the path is one rgb-lib takes
#guard follows bobRecv.2.batchTransferIdx [bobRecv.1, bobGot.1, bobSafe, bobDone]
  [.waitingCounterparty, .waitingSafeHeight, .waitingConfirmations, .settled]

/-! ## Listings -/

-- Bob lists one NIA asset, with its balance
#guard (bobDone.listAssets).nia.map (·.map (·.balance)) == some [⟨100, 100, 100⟩]
#guard (bobDone.listAssets).uda == some [] && (bobDone.listAssets [.nia]).uda == none
-- Carol's transfers of the asset: received 300 (settled), sent 100 (waiting confirmations)
#guard ((carolSettled.listTransfers wC2 (.id usdt)).map fun l => l.map (·.kind))
  == .ok [.receiveBlind]
#guard ((toBobEnd.1.listTransfers wC3 (.id usdt)).map fun l => l.map (fun t => (t.kind, t.status)))
  == .ok [(.receiveBlind, .settled), (.send, .waitingConfirmations)]
#guard (bob1.listTransfers world2 (.id "rgb:none")) matches .error (.assetNotFound _)
-- by transaction: only its transfers; an unknown TXID gives none, an unknown batch is refused
#guard ((toBobEnd.1.listTransfers wC3 (.id usdt) (.txid (toString toBob.2.txid))).map fun l =>
  l.map (·.kind)) == .ok [.send]
#guard (toBobEnd.1.listTransfers wC3 .anyOrNone (.txid "00000000")).map (·.length) == .ok 0
#guard (toBobEnd.1.listTransfers wC3 .anyOrNone (.batchTransfer 999)).map (·.length)
  == .error (.batchTransferNotFound 999)
-- a receive of any asset is listed under no asset until a consignment names the asset
#guard ((bobRecv.1.listTransfers wC2 .none).map fun l => l.map (·.kind)) == .ok [.receiveBlind]
#guard (toBobEnd.1.listTransfers wC3 .none).map (·.length) == .ok 0

/-! ## The consistency check -/

-- Carol's UTXOs spent by another wallet with her keys: going online reports it
def carolNow : Wallet := toBobEnd.1
def stolen : Outpoint := (carolNow.db.txos.find? fun t => !t.spent && t.exists_ && wC4.chain.isUnspent t.outpoint).get!.outpoint
def wThief : World :=
  let thief := wC4.chain.ownerSigned (mkTx [stolen] [⟨500, .p2wpkh "thief"⟩])
  { wC4 with chain := (wC4.chain.broadcast thief).toOption.get! }
#guard (carolNow.goOnline wThief).2.2 matches .error (.inconsistency _)
#guard (carolNow.goOnline wC4).2.2 == .ok ()

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.SafeHeightScenario
