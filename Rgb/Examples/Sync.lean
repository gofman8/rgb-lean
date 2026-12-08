import Rgb.Examples.ProxyTransfer

/-!
# Sync scenarios

A wallet sees the chain through BDK: a payment shows only after a sync or the wallet's own
broadcast. The `sync` call and its errors; `skip_sync` of the balance, the listing,
`create_utxos` and `send_btc`; `drain_to`, which always syncs; a full scan's stop gap, a full
sync of the revealed scripts and a fast sync's vanilla lookback; a conflicting transaction BDK
holds as canonical; the scripts of failed witness receives, watched for a grace time; a TXO
flagged while a receive on its script is pending; a refresh settling a witness receive without
its sync. Through a Bitcoin Core node, with and without block filters: a payment seen from the
mempool, then from its block; a node gone; every payment whatever the options; the lookahead
instead of a stop gap; block filters matched again after a reveal; a reorganisation; evictions at
the node's tip only; a replacement entering as a conflict; a vanilla sync seeing a colored output.
-/

namespace Rgb.Examples.SyncScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Examples.ProxyTransferScenario

/-- Eve: a wallet with no bitcoins, online without the consistency check, and her vanilla
address #0. -/
def eve0 : Wallet := (Wallet.create dataOf (keysOf "eve")).toOption.get!
def eveAddr : String × Wallet := eve0.getAddress world2.now
def eveOn : Wallet × Online × Result Unit :=
  eveAddr.2.goOnline world2 (skipConsistencyCheck := true)
def eve : Wallet := eveOn.1
def eveO : Online := eveOn.2.1

/-- `world` with a payment of `n` sats to `s` waiting in the mempool, from a faucet output funded
first (`salt` tells the faucet outputs apart). -/
def payTo (world : World) (s : Script) (n salt : Nat) : World :=
  let (c, o) := world.chain.fund (.other "faucet") (n + 1000).toUInt64 salt
  { world with chain := (c.broadcast (c.ownerSigned (mkTx [o] [⟨n.toUInt64, s⟩]))).toOption.getD c }

def zero : Balance := ⟨0, 0, 0⟩

/-- A colored fast sync that must succeed. -/
def colSync (w : Wallet) (world : World) : Wallet := (w.fastSyncColored world).toOption.get!

/-! ## The sync call and skip_sync -/

-- the wallet must be online, with its session's handle
#guard (eveAddr.2.sync world2 ⟨0⟩ ⟨.colored, .fastSync⟩).map (·.vanillaNext) == .error .offline
#guard (eve.sync world2 ⟨eveO.id + 1⟩ ⟨.colored, .fastSync⟩).map (·.vanillaNext)
  == .error .cannotChangeOnline
-- going online again keeps the session and stores the sync options
def eveAgain : Wallet × Online × Result Unit :=
  eve.goOnline world2 (skipConsistencyCheck := true) (vanillaSyncLookback := 21)
#guard eve.vanillaSyncLookback == 20 && eveAgain.2.1 == eveO && eveAgain.1.vanillaSyncLookback == 21

/-- A payment of 100 000 sats to Eve's address #0, unconfirmed, then mined. -/
def wE : World := payTo world2 (scriptOf eveAddr.1) 100000 1
def wE1 : World := mined wE
-- a payment shows only after a sync
#guard eve.btcBalance == ⟨zero, zero⟩ && eve.listUnspents == []
-- a sync not skipped needs the handle of the wallet's session; a skipped one checks nothing
#guard (eve.getBtcBalance wE none false).map (·.2) == .error .onlineNeeded
#guard (eveAddr.2.getBtcBalance wE (some ⟨0⟩) false).map (·.2) == .error .offline
#guard (eveAddr.2.listUnspentsWithSync wE (some ⟨0⟩) false false).map (·.2) == .error .offline
#guard (eve.getBtcBalance wE (some ⟨eveO.id + 1⟩) true).map (·.2) == .ok ⟨zero, zero⟩
#guard (eve.getBtcBalance wE (some eveO) false).map (·.2.vanilla) == .ok ⟨0, 100000, 100000⟩
/-- Eve after a vanilla fast sync of the unconfirmed payment. -/
def eveSeen : Wallet := (eve.sync wE eveO ⟨.vanilla 20, .fastSync⟩).toOption.get!
-- mined, it stays unconfirmed in her view until a sync
#guard eveSeen.btcBalance.vanilla == ⟨0, 100000, 100000⟩ &&
  (eveSeen.getBtcBalance wE1 (some eveO) true).map (·.2.vanilla) == .ok ⟨0, 100000, 100000⟩
#guard (eveSeen.getBtcBalance wE1 (some eveO) false).map (·.2.vanilla)
  == .ok ⟨100000, 100000, 100000⟩
#guard (eve.listUnspentsWithSync wE1 (some eveO) false true).map (·.2.length) == .ok 0 &&
  (eve.listUnspentsWithSync wE1 (some eveO) false false).map (·.2.length) == .ok 1

-- creating UTXOs without a sync does not see the payment
#guard (eve.createUtxos wE1 eveO true (skipSync := true)).map (·.2.2)
  matches .error (.insufficientBitcoins _ _)
/-- Eve after a vanilla fast sync of the mined payment. -/
def eveV : Wallet := (eve.sync wE1 eveO ⟨.vanilla 20, .fastSync⟩).toOption.get!
def eveMade : Wallet × World × Nat :=
  (eveV.createUtxos wE1 eveO true (skipSync := true)).toOption.get!
-- after it they are made; the wallet's broadcast shows them at once, and a sync keeps them
#guard eveV.listUnspents.length == 1 && eveMade.2.2 == 5 && eveMade.1.listUnspents.length == 6
#guard (eveMade.1.sync eveMade.2.1 eveO ⟨.colored, .fastSync⟩).map (·.listUnspents.length)
  == .ok 6
-- two sends without a sync: the second spends the change of the first, which its broadcast
-- applied
def sent1 : Wallet × World × Txid :=
  (eveV.sendBtc wE1 eveO payee 1000 1 (skipSync := true)).toOption.get!
#guard (sent1.1.sendBtc sent1.2.1 eveO payee 1000 1 (skipSync := true)).map
  (fun (_, w, t) => (w.chain.findTx? t).any (·.spends ⟨sent1.2.2, 1⟩))
  == .ok true
-- `drain_to` syncs both keychains whatever was synced before
#guard (eve.drainTo wE1 eveO payee 1).map (fun (_, w, t) => (w.chain.findTx? t).map (·.totalOut))
  == .ok (some (100000 - Tx.vsizeOf 1 1))

/-! ## Strategies -/

/-- A payment to vanilla #21 only, then one to #20 too. -/
def wF1 : World := payTo wE1 (eve.vanillaScript 21) 7000 2
def wF2 : World := payTo wF1 (eve.vanillaScript 20) 6000 3
/-- The revealed vanilla scripts and the vanilla balance after a sync. -/
def vanillaAfter (w : World) (opts : SyncOptions) : Result (Nat × Nat) :=
  (eveV.sync w eveO opts).map fun w => (w.vanillaNext, w.btcBalance.vanilla.future)
-- a full scan stops after 20 unused scripts in a row: #1 to #20 hide #21
#guard vanillaAfter wF1 ⟨.vanilla 20, .fullScan⟩ == .ok (1, 100000)
-- a used #20 resets the count: both are found, and the keychain is revealed up to #21
#guard vanillaAfter wF2 ⟨.vanilla 20, .fullScan⟩ == .ok (22, 113000)
-- a full sync queries the revealed scripts only
#guard vanillaAfter wF2 ⟨.vanilla 20, .fullSync⟩ == .ok (1, 100000)
def esploraUrl : String := "http://127.0.0.1:8094/regtest/api"
/-- `w` with rgb-lib's test Esplora server. -/
def withEsplora (w : World) : World :=
  w.withIndexer esploraUrl ⟨.esplora [], .bitcoinRegtest, false⟩
/-- Eve, synced at `wE1`, online with the Esplora server. -/
def eveEs : Wallet × Online × Result Unit :=
  eveV.goOnline (withEsplora wF1) (skipConsistencyCheck := true) (indexer := .esplora esploraUrl)
-- Esplora checks the count of unused scripts at the end of each batch of 5: #20 brings it to 20
-- within the batch #20 to #24, whose #21 resets it
#guard (eveEs.1.sync (withEsplora wF1) eveEs.2.1 ⟨.vanilla 20, .fullScan⟩).map
  (fun w => (w.vanillaNext, w.btcBalance.vanilla.future)) == .ok (22, 107000)
/-- Eve with vanilla #1 and #2 revealed and a payment to #2 synced, then a payment to #0. -/
def eveRev : Wallet := ((eveV.getAddress wE1.now).2.getAddress wE1.now).2
def wG1 : World := payTo wE1 (eve.vanillaScript 2) 3000 4
def eveG : Wallet := (eveRev.sync wG1 eveO ⟨.vanilla 20, .fastSync⟩).toOption.get!
def wG2 : World := payTo wG1 (scriptOf eveAddr.1) 2000 5
-- a fast sync checks `lookback` scripts before the last used one, #2
#guard eveG.btcBalance.vanilla.future == 103000
#guard (eveG.sync wG2 eveO ⟨.vanilla 1, .fastSync⟩).map (·.btcBalance.vanilla.future) == .ok 103000
#guard (eveG.sync wG2 eveO ⟨.vanilla 2, .fastSync⟩).map (·.btcBalance.vanilla.future) == .ok 105000
#guard (eveG.sync wG2 eveO ⟨.vanilla 0, .fullSync⟩).map (·.btcBalance.vanilla.future) == .ok 105000

/-! ## A conflicting transaction -/

/-- Eve's payment broadcast, then another transaction spending her UTXO, mined. -/
def eveSent : Wallet × World × Txid := (eveV.sendBtc wE1 eveO payee 1000 1).toOption.get!
def wThief : World :=
  let thief := wE1.chain.ownerSigned
    (mkTx (((eveV.localUnspents.map (·.outpoint))).take 1) [⟨90000, .p2wpkh "thief"⟩])
  mined { wE1 with chain := (wE1.chain.broadcast thief).toOption.getD wE1.chain }
-- until a sync her view holds her payment; after it, the confirmed conflict replaces it
#guard eveSent.1.btcBalance.vanilla.future == 100000 - 1000 - Tx.vsizeOf 1 2 &&
  (eveSent.1.sync wThief eveO ⟨.vanilla 20, .fastSync⟩).map (·.btcBalance.vanilla.future) == .ok 0
#guard (eveSent.1.sync wThief eveO ⟨.vanilla 20, .fastSync⟩).map
  (fun w => w.canonicalTxs.any (·.1.txid == eveSent.2.2)) == .ok false

/-! ## Failed witness receives -/

/-- A witness receive of Eve, out of band. -/
def eveRecv : Wallet × ReceiveData :=
  received (eve.witnessReceive world2 none (.fungible 66) (world2.now + 86400)
    (online := some eveO))
def recvIdx : Nat := eveRecv.2.batchTransferIdx
/-- Alice's donation of 66 USDT and 1000 sats to the receive. -/
def donation : Wallet × SendBeginResult :=
  let r : Recipient := { recipientId := eveRecv.2.recipientId, assignment := .fungible 66
                         witnessData := some ⟨1000, none⟩ }
  (alice5.sendBegin world2 aliceO [(usdt, [r])] true 1 1 (world2.now + 3600)).toOption.get!
def donated : Wallet × World × OperationResult :=
  (donation.1.sendEnd world2 aliceO (donation.1.signed donation.2.psbt)).toOption.get!
def donationTxid : Txid := donation.2.txid
def wDonated : World := mined donated.2.1
/-- Each TXO: its transaction, whether it exists and whether it waits for a witness receive. -/
def txoFlags (w : Wallet) : List (Txid × Bool × Bool) :=
  w.db.txos.map fun t => (t.outpoint.txid, t.exists_, t.pendingWitness)

/-- The receive failed. -/
def eveFailed : Wallet := (eveRecv.1.failTransfers world2 eveO (some recvIdx)).1
#guard eveRecv.1.db.pendingWitnessScripts.length == 1 && statusOf eveFailed recvIdx == some .failed
-- within the grace time a fast sync keeps watching its script
#guard (colSync eveFailed world2).db.pendingWitnessScripts.length == 1
-- a payment to it is an ordinary TXO: its allocation is not Eve's, the script goes
def eveH1 : Wallet := colSync eveFailed wDonated
#guard txoFlags eveH1 == [(donationTxid, true, false)] && eveH1.db.pendingWitnessScripts == [] &&
  eveH1.listUnspents.all (·.rgbAllocations.isEmpty) && eveH1.listAssets.isEmpty
#guard ((eveH1.refresh wDonated eveO).map fun r => statusOf r.1 recvIdx) == .ok (some .failed)
#guard (eveH1.blindReceive wDonated none (.fungible 5) exp (online := some eveO)) matches .ok _
-- past the grace time a fast sync drops the script: only a full sync finds the payment
def eveNoGrace : Wallet :=
  (eveFailed.goOnline world2 (skipConsistencyCheck := true) (failedWitnessReceiveGraceSecs := 0)).1
def eveH2 : Wallet := colSync eveNoGrace world2
#guard eveH2.db.pendingWitnessScripts == [] && (colSync eveH2 wDonated).db.txos == []
#guard (eveH2.sync wDonated eveO ⟨.colored, .fullSync⟩).map txoFlags
  == .ok [(donationTxid, true, false)]
-- paid before its consignment arrives, the TXO is flagged and takes no blind receive
def eveH3 : Wallet := colSync eveRecv.1 donated.2.1
#guard txoFlags eveH3 == [(donationTxid, true, true)] && eveH3.db.pendingWitnessScripts == []
#guard (eveH3.blindReceive donated.2.1 none (.fungible 5) exp (online := some eveO))
  matches .error .insufficientAllocationSlots
-- refusing the receive's consignment frees it
def eveRefused : Wallet :=
  let b := (eveH3.db.batch? recvIdx).getD default
  let tr := ((eveH3.db.incomingTransfer? recvIdx).map (·.2)).getD default
  (((eveH3.refuseConsignment b tr .outOfBand).exec donated.2.1).1.toOption.get!).1
#guard txoFlags eveRefused == [(donationTxid, true, false)] &&
  (eveRefused.blindReceive donated.2.1 none (.fungible 5) exp (online := some eveO)) matches .ok _

/-! ## A TXO waiting while a receive on its script is pending -/

/-- Two witness receives of Eve on one address, through the proxy, and Alice's 5000 sats to it,
mined. -/
def eveP1 : Wallet × World × ReceiveData :=
  (eve.witnessReceive wp none (.fungible 5) exp [endpoint] (online := some eveO)).toOption.get!
def pScript : Script := (scriptOfRecipientId eveP1.2.2.recipientId).get!
def eveP2 : Wallet × World × ReceiveData :=
  (eveP1.1.witnessReceive eveP1.2.1 none (.fungible 5) exp [endpoint] (online := some eveO)
    (address := eveP1.2.2.address)).toOption.get!
def wShared : World :=
  mined (alice5.sendBtc eveP2.2.1 aliceO (eveP1.2.2.address.getD "") 5000 1).toOption.get!.2.1
def eveI : Wallet := colSync eveP2.1 wShared
-- the TXO waits for the receives, and the shared script stays watched
#guard (txoFlags eveI).map (·.2.2) == [true] && eveI.db.pendingWitnessScripts == [pScript]
/-- Fail a receive of Eve, then a colored fast sync. -/
def failThenSync (w : Wallet) (i : Nat) : Wallet :=
  colSync (w.failTransfers wShared eveO (some i)).1 wShared
def eveI1 : Wallet := failThenSync eveI eveP1.2.2.batchTransferIdx
def eveI2 : Wallet := failThenSync eveI1 eveP2.2.2.batchTransferIdx
-- failing one receive keeps it waiting; failing both frees it
#guard statusOf eveI1 eveP1.2.2.batchTransferIdx == some .failed &&
  (txoFlags eveI1).map (·.2.2) == [true]
#guard statusOf eveI2 eveP2.2.2.batchTransferIdx == some .failed &&
  (txoFlags eveI2).map (·.2.2) == [false]

/-! ## A witness receive settled without its sync -/

/-- Eve takes the donation's consignment once it is mined. -/
def eveGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  (eveRecv.1.provideOutOfBandConsignment (handOver wDonated (sentOf donated)) eveO
    oobPath).toOption.get!
def eveSettled : Wallet :=
  (eveGot.1.refresh (mined eveGot.2.1) eveO (skipSync := true)).toOption.get!.1
-- skipping the sync, it settles with its TXO not existing, no longer waiting
#guard statusOf eveSettled recvIdx == some .settled &&
  txoFlags eveSettled == [(donationTxid, false, false)]
-- a fast sync no longer watches its script; a full sync registers the output
#guard txoFlags (colSync eveSettled wDonated) == [(donationTxid, false, false)]
#guard (eveSettled.sync wDonated eveO ⟨.colored, .fullSync⟩).map txoFlags
  == .ok [(donationTxid, true, false)]

/-! ## Through a Bitcoin Core node -/

def nodeUrl : String := "http://127.0.0.1:18443"
def noFiltersUrl : String := "http://127.0.0.1:18444"
def nodeAuth : BitcoindAuth := .userPass "user" "default_password"
/-- `w` with rgb-lib's test nodes, with and without a block filter index. -/
def withNodes (w : World) : World :=
  let node (filters : Bool) : IndexerServer :=
    ⟨.bitcoind { rpcUsers := [("user", "default_password")], blockFilters := filters },
     .bitcoinRegtest, false⟩
  (w.withIndexer nodeUrl (node true)).withIndexer noFiltersUrl (node false)
/-- Eve with her address #0, online through the node at `url`. -/
def eveOnNode (url : String) : Wallet × Online :=
  let r := eveAddr.2.goOnline (withNodes world2) (skipConsistencyCheck := true)
    (indexer := .bitcoind url nodeAuth)
  (r.1, r.2.1)
/-- A sync of Eve's wallet `w` through the node at `url` in `world`. -/
def nodeSync (url : String) (world : World) (opts : SyncOptions := ⟨.vanilla 20, .fastSync⟩)
    (w : Wallet := (eveOnNode url).1) : Result Wallet :=
  w.sync (withNodes world) (eveOnNode url).2 opts
/-- The vanilla keychain's revealed scripts and future balance after a sync. -/
def revealedFuture (r : Result Wallet) : Result (Nat × Nat) :=
  r.map fun w => (w.vanillaNext, w.btcBalance.vanilla.future)

-- through either node a payment shows unconfirmed from the mempool, then confirmed from its block
#guard [nodeUrl, noFiltersUrl].all fun url =>
  let (w, o) := eveOnNode url
  ((w.getBtcBalance (withNodes wE) (some o) false).bind fun (w, b) =>
    (w.getBtcBalance (withNodes wE1) (some o) false).map fun (_, b') => (b.vanilla, b'.vanilla))
  == .ok (⟨0, 100000, 100000⟩, ⟨100000, 100000, 100000⟩)
-- no output the payment spends comes from the node: the listing panics on its fee
#guard (nodeSync noFiltersUrl wE1).map (·.listTransactions)
  == .ok (.error (.internal (Wallet.missingTxOutPanic
    [(world2.chain.fund (.other "faucet") 101000 1).2])))
/-- Eve's output the payment made, and a second faucet output. -/
def evePaid : Outpoint := ((wE.chain.mempool.getLast?).map (·.outpoint 0)).get!
def faucet2 : Chain × Outpoint := wE1.chain.fund (.other "faucet") 5000 2
/-- A spend of both, mined. -/
def wSpent : World :=
  let c := faucet2.1
  let spend := c.ownerSigned (mkTx [evePaid, faucet2.2] [⟨104000, .other "faucet"⟩])
  { wE1 with chain := ((c.broadcast spend).toOption.getD c).mine }
-- the newest transaction panics first, naming only the output BDK lacks, not Eve's
#guard (nodeSync noFiltersUrl wSpent).map (·.listTransactions)
  == .ok (.error (.internal (Wallet.missingTxOutPanic [faucet2.2])))
-- through Electrum the output it spends comes along: the listing shows its fee
#guard eveSeen.listTransactions.map (·.map (·.fee)) == .ok [1000]
-- a node gone fails the sync with its client's error, alone through block filters
def refused : String :=
  "JSON-RPC error: transport error: Couldn't connect to host: Connection refused (os error 111)"
def syncGone (url : String) : Result Nat :=
  ((eveOnNode url).1.sync ((withNodes wE).dropIndexer url) (eveOnNode url).2
    ⟨.colored, .fastSync⟩).map (·.vanillaNext)
#guard syncGone noFiltersUrl == .error (.indexer s!"Bitcoind error: {refused}") &&
  syncGone nodeUrl == .error (.indexer refused)
-- whatever the options, the blocks bring every payment: a colored fast sync sees a vanilla one,
-- which one through Electrum does not ask for
#guard (nodeSync nodeUrl wE1 ⟨.colored, .fastSync⟩).map (·.btcBalance.vanilla.future)
  == .ok 100000 &&
  (eve.sync wE1 eveO ⟨.colored, .fastSync⟩).map (·.btcBalance.vanilla.future) == .ok 0
-- the lookahead, not a stop gap, bounds the scripts: #21 is found past 20 unused ones
#guard revealedFuture (nodeSync noFiltersUrl wF1) == .ok (22, 107000)
/-- A payment to vanilla #30 mined, then one to #10 mined. -/
def wJ : World :=
  mined (payTo (mined (payTo wE1 (eve.vanillaScript 30) 4000 6)) (eve.vanillaScript 10) 3000 7)
-- block by block, #30 is past the lookahead when its block comes; the block filters, matched again
-- once #10 reveals more scripts, find it
#guard revealedFuture (nodeSync noFiltersUrl wJ) == .ok (11, 103000) &&
  revealedFuture (nodeSync nodeUrl wJ) == .ok (31, 107000)

/-- The payment to Eve's #0. -/
def payment : Tx := wE.chain.mempool.head!
/-- The block mining the payment replaced by one without it. -/
def wR : World := mined { wE1 with chain := (wE1.chain.rollback 1).evict payment.txid }
/-- Eve through the node without filters, synced once the payment was mined. -/
def eveR : Wallet := (nodeSync noFiltersUrl wE1).toOption.get!
-- the block replacing its block leaves the payment unconfirmed; the next sync evicts it
#guard (nodeSync noFiltersUrl wR (w := eveR)).map (·.btcBalance.vanilla) == .ok ⟨0, 100000, 100000⟩
#guard ((nodeSync noFiltersUrl wR (w := eveR)).bind (nodeSync noFiltersUrl wR (w := ·))).map
  (·.btcBalance.vanilla) == .ok zero
/-- Eve through the node without filters, having seen the payment in the mempool. -/
def eveM : Wallet := (nodeSync noFiltersUrl wE).toOption.get!
-- at the node's tip a sync evicts what the mempool lacks; behind it (the funding block rolled
-- back), nothing
#guard (nodeSync noFiltersUrl { wE with chain := wE.chain.evict payment.txid } (w := eveM)).map
  (·.btcBalance.vanilla) == .ok zero
#guard (nodeSync noFiltersUrl { wE with chain := (wE.chain.rollback 1).evict payment.txid }
  (w := eveM)).map (·.btcBalance.vanilla) == .ok ⟨0, 100000, 100000⟩
/-- The payer's replacement of the payment, paying another script, mined. -/
def replacement : Tx :=
  wE.chain.ownerSigned (mkTx [payment.inputs.head!.prevout] [⟨99000, .p2wpkh "other"⟩])
def wRepl : World :=
  let c := wE.chain.evict payment.txid
  mined { wE with chain := (c.broadcast replacement).toOption.getD c }
-- block by block, the replacement enters BDK's graph as a conflict of the payment; through block
-- filters its block does not match, and the payment, gone from the mempool, is evicted
#guard [noFiltersUrl, nodeUrl].map (fun url =>
    (nodeSync url wRepl (w := (nodeSync url wE).toOption.get!)).map fun w =>
      ((w.bdk.tx? replacement.txid).isSome, w.btcBalance.vanilla.future))
  == [.ok (true, 0), .ok (false, 0)]
/-- Eve with the donated witness receive not refreshed, online through the node with filters. -/
def eveDN : Wallet × Online × Result Unit :=
  eveRecv.1.goOnline (withNodes wDonated) (skipConsistencyCheck := true)
    (indexer := .bitcoind nodeUrl nodeAuth)
-- a vanilla sync through the node sees the donation's colored output, which the database does not
-- know yet; sending bitcoins does not spend it
#guard (eveDN.1.sync (withNodes wDonated) eveDN.2.1 ⟨.vanilla 20, .fastSync⟩).map (fun w =>
  (w.localUnspents.map (·.outpoint.txid), w.db.txos.length)) == .ok ([donationTxid], 0)
#guard (eveDN.1.sendBtc (withNodes wDonated) eveDN.2.1 payee 500 1).map (·.2.2)
  matches .error (.insufficientBitcoins _ 0)

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.SyncScenario
