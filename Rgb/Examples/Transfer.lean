import Rgb.Lib.Refresh
import Rgb.Lib.StateMachine
import Rgb.Examples.Wallet

/-!
# Transfer scenarios

Alice issues 1000 USDT and sends 600 to Bob with the out-of-band exchange: Bob
creates a blind receive, Alice prepares and signs the transfer, Bob checks the
consignment and ACKs, Alice broadcasts, a block confirms it, and both refresh to
settled. Then a donation, witness receives, a donated witness output `send_btc` leaves
alone before its receive is refreshed, the inputs and change slots of a send, and the
failure paths.
-/

namespace Rgb.Examples.TransferScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario

/-- Bob: a wallet with five colored UTXOs on the same chain. -/
def bob0 : Wallet := (Wallet.create dataOf (keysOf "bob")).toOption.get!
def bobFund : String × Wallet := bob0.getAddress world1.now
def worldB : World := { world1 with chain := (world1.chain.fund (scriptOf bobFund.1) 50000 9).1 }
def bobOnline : Wallet × Online × Result Unit := bobFund.2.goOnline worldB
def bobO : Online := bobOnline.2.1
def bobCreated : Wallet × World × Nat := (bobOnline.1.createUtxos worldB bobO false).toOption.get!
def bob1 : Wallet := bobCreated.1
def world2 : World := { bobCreated.2.1 with chain := bobCreated.2.1.chain.mine, now := 1700001000 }

/-- Alice goes online in the same world with her issued USDT. -/
def aliceOn : Wallet × Online × Result Unit := alice4.goOnline world2
def alice5 : Wallet := aliceOn.1
def aliceO : Online := aliceOn.2.1

#guard aliceOn.2.2 == .ok ()
#guard alice5.assetBalance usdt == .ok ⟨1000, 1000, 1000⟩

/-! ## Blind receive and send, out of band -/

/-- The wallet and receive data of a receive that must succeed (out of band: the world stays). -/
def received (r : Result (Wallet × World × ReceiveData)) : Wallet × ReceiveData :=
  let (w, _, d) := r.toOption.get!
  (w, d)

def recv : Wallet × ReceiveData :=
  received (bob1.blindReceive world2 none (.fungible 600) (world2.now + 86400))
def bob2 : Wallet := recv.1
def invoice : ReceiveData := recv.2

-- Bob does not know the asset yet: a receive naming it is refused
#guard (bob1.blindReceive world2 (some usdt) (.fungible 600) (world2.now + 86400)).map
    (·.2.2.invoice)
  == .error (.assetNotFound usdt)
-- the receive waits for its counterparty and reserves a slot on a Bob UTXO
#guard statusOf bob2 invoice.batchTransferIdx == some .waitingCounterparty
#guard ((bob2.listUnspents).filter (·.pendingBlinded == 1)).length == 1

def toBob : Recipient := { recipientId := invoice.recipientId, assignment := .fungible 600 }

def begun : Wallet × SendBeginResult :=
  (alice5.sendBegin world2 aliceO [(usdt, [toBob])] false 1 1 (world2.now + 3600)).toOption.get!
def ended : Wallet × World × OperationResult :=
  (begun.1.sendEnd world2 aliceO (begun.1.signed begun.2.psbt)).toOption.get!
def alice6 : Wallet := ended.1
def consignment : Consignment := (sentOf ended)

-- Alice waits for Bob's ACK; her 600 are pending out, the 400 change pending in
#guard alice6.transferStatuses usdt |>.map (·.2.1) |>.contains .waitingCounterparty
#guard alice6.assetBalance usdt == .ok ⟨1000, 400, 0⟩
/-- The change UTXOs `list_transfers` shows for Alice's send in `w`. -/
def sendChange (w : Wallet) : Option (List Outpoint) :=
  (((w.listTransfers world2 (.id usdt)).toOption.getD []).find? (·.kind == .send)).map
    (·.changeUtxos)
/-- Alice with a second change coloring on the send's change UTXO. -/
def twoChanges : Wallet :=
  let extra := (alice6.db.colorings.filter (·.type == .change)).map
    fun c => { c with idx := c.idx + alice6.db.next }
  { alice6 with db := { alice6.db with
      colorings := alice6.db.colorings ++ extra, next := 2 * alice6.db.next } }
-- a change UTXO is listed once, however many change colorings put state on it
#guard (sendChange alice6).map (·.length) == some 1 && sendChange twoChanges == sendChange alice6
-- the consignment carries genesis and the transfer bundle
#guard consignment.bundles.length == 1 && consignment.genesis.contractId.d.data != ""
-- the builder sorts the assignments by seal: Alice's revealed change before Bob's concealed seal
#guard (consignment.bundles.flatMap (·.bundle.knownTransitions)).map (fun kt =>
    ((kt.transition.assignments.find? Schemas.osAsset).map (·.seals.map (·.isRevealed))).getD [])
  == [[true, false]]

/-- Bob checks the consignment and ACKs (out of band). -/
def bobGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  (bob2.provideOutOfBandConsignment (handOver world2 consignment) bobO oobPath).toOption.get!
/-- Alice's consignment with an SPV proof at height 0, out of the bounds of its type. -/
def unboundedCons : Consignment :=
  { consignment with bundles := consignment.bundles.map ({ · with spvProof := some default }) }

-- a consignment that does not load within the bounds of its types is refused
#guard (bob2.provideOutOfBandConsignment (handOver world2 unboundedCons) bobO oobPath).map (·.2.2)
  == .error (.invalidFilePath oobPath)
/-- The error of a call to the session's indexer once nothing answers at its URL. -/
def indexerGone : Error :=
  .indexer (IndexerProtocol.electrum.indexerError IndexerProtocol.electrum.noAnswer)
-- a witness the stash cannot resolve is an indexer error with the resolver's text
#guard Wallet.stockError (.witnessUnresolved default .wrongChainNet) == .indexer
  s!"cannot resolve witness {(default : Txid)}: resolver is for another chain-network pair"
-- the receive takes its safe height and its witnesses from the session's indexer
#guard (bob2.provideOutOfBandConsignment
    (handOver (world2.dropIndexer defaultIndexerUrl) consignment) bobO oobPath).map (·.2.2)
  == .error indexerGone
/-- That handover as a step: its result and the world it leaves. -/
def goneStep : Result (Wallet × List (Nat × RefreshedTransfer)) × World :=
  (bob2.provideOutOfBandConsignmentStep oobPath).run
    (handOver (world2.dropIndexer defaultIndexerUrl) consignment)
/-- The consignment paths `list_transfers` gives Bob's transfers in `world`. -/
def bobPaths (world : World) : Result (List (Option String)) :=
  (bob2.listTransfers world .anyOrNone).map (·.map (·.consignmentPath))
-- the copy at the receive's path stays, where `list_transfers` finds it
#guard goneStep.1.map (·.2) == .error indexerGone && bobPaths world2 == .ok [none] &&
  bobPaths goneStep.2 ==
    .ok [bob2.db.transfers.head?.map bob2.receiveConsignmentPath]
def bob3 : Wallet := bobGot.1

#guard bobGot.2.2 == [(invoice.batchTransferIdx, ⟨some .waitingBroadcast, none⟩)]
#guard bob3.assetBalance usdt == .ok ⟨0, 600, 0⟩

/-- Alice receives the ACK and broadcasts. -/
def acked : Wallet × World × Option OperationResult :=
  (alice6.provideOutOfBandAck world2 aliceO invoice.recipientId).toOption.get!
def alice7 : Wallet := acked.1
def world3 : World := { acked.2.1 with chain := acked.2.1.chain.mine, now := world2.now + 600 }

-- the ACK completes the batch: its result, with the entropy of the begin
#guard acked.2.2 == begun.2.batchTransferIdx.map (⟨begun.2.txid, ·, begun.2.details.entropy⟩)
#guard (world3.chain.confirmations begun.2.txid) == 1
/-- Alice's colored UTXOs as `list_unspents` shows them: amounts and settled flags. -/
def aliceListed (settledOnly : Bool) : List (List (Assignment × Bool)) :=
  ((alice7.listUnspents settledOnly).filter (·.utxo.colorable)).map
    (·.rgbAllocations.map fun a => (a.assignment, a.settled))
-- the spent inputs of the send waiting for confirmations stay listed, their allocations settled
#guard aliceListed false
  == [[(.fungible 600, true)], [(.fungible 400, true)], [], [], [], [(.fungible 400, false)]]
-- `settledOnly` hides the 400 change still to settle, not its UTXO
#guard aliceListed true == [[(.fungible 600, true)], [(.fungible 400, true)], [], [], [], []]
-- the send's spent inputs are listed while it waits for confirmations
#guard ((alice7.listUnspents).filter (·.utxo.colorable)).map
  (begun.2.psbt.tx.spends ·.utxo.outpoint) == [true, true, false, false, false, false]

/-- Both refresh: one confirmation is enough. -/
def bobDone : Wallet × World × List (Nat × RefreshedTransfer) :=
  (bob3.refresh world3 bobO).toOption.get!
def aliceDone : Wallet × World × List (Nat × RefreshedTransfer) :=
  (alice7.refresh world3 aliceO).toOption.get!

#guard bobDone.1.transferStatuses usdt == [(invoice.batchTransferIdx, .settled, .receiveBlind)]
-- the confirmations come from the session's indexer: without it the transfer's refresh fails
#guard (bob3.refresh (world3.dropIndexer defaultIndexerUrl) bobO).map (·.2.2)
  == .ok [(invoice.batchTransferIdx, ⟨none, some indexerGone⟩)]
#guard bobDone.1.assetBalance usdt == .ok ⟨600, 600, 600⟩
#guard aliceDone.1.assetBalance usdt == .ok ⟨400, 400, 400⟩
-- once settled, the send's spent inputs leave the listing: only its change keeps an allocation
#guard ((aliceDone.1.listUnspents).filter (·.utxo.colorable)).map
  (fun u => (u.utxo.outpoint.txid == begun.2.txid, u.rgbAllocations.map (·.assignment)))
  == [(false, []), (false, []), (false, []), (true, [.fungible 400])]
-- settling changes only the sender's status: its stash keeps the witness as the broadcast left
-- it, while the receiver's stash accepted it mined
#guard aliceDone.1.stock.ord? begun.2.txid == some .tentative &&
  (bobDone.1.stock.ord? begun.2.txid).any (· matches .mined _)
-- Bob's stash knows every revealed allocation of the history (Alice's issuance of
-- 600 + 400, her change of 400, his 600); what Bob owns is what sits on his UTXOs
#guard ((bobDone.1.stock.allocations consignment.contractId).map (·.2.2)).length == 4
#guard ((bobDone.1.stock.allocations consignment.contractId).filter fun (o, _, _) =>
  bobDone.1.db.txos.any (·.outpoint == o)).map (·.2.2) == [.amount 600]

/-! ## Rules of send -/

-- more than the wallet holds: the error carries what the selected inputs hold
#guard (alice5.sendBegin world2 aliceO [(usdt, [{ toBob with assignment := .fungible 2000 }])] false 1 1
    (world2.now + 3600)).map (·.2.txid)
  == .error (.insufficientAssignments usdt { fungible := 1000 })
-- a zero amount, an empty recipient map, an operation expiring too soon
#guard (alice5.sendBegin world2 aliceO [(usdt, [{ toBob with assignment := .fungible 0 }])] false 1 1
    (world2.now + 3600)).map (·.2.txid) == .error .invalidAmountZero
#guard (alice5.sendBegin world2 aliceO [] false 1 1 (world2.now + 3600)).map (·.2.txid) == .error .invalidRecipientMap
#guard (alice5.sendBegin world2 aliceO [(usdt, [toBob])] false 1 1 (world2.now + 60)).map (·.2.txid)
  == .error .invalidExpiration
-- the same recipient twice
#guard (alice5.sendBegin world2 aliceO [(usdt, [toBob, toBob])] false 1 1 (world2.now + 3600)).map (·.2.txid)
  == .error .recipientIdDuplicated
-- a recipient of another network
#guard (alice5.sendBegin world2 aliceO
    [(usdt, [{ toBob with recipientId := "bc" ++ (invoice.recipientId.drop 4).toString }])] false 1 1
    (world2.now + 3600)).map (·.2.txid) == .error .invalidRecipientNetwork
-- an assignment the schema does not support
#guard (alice5.sendBegin world2 aliceO [(usdt, [{ toBob with assignment := .nonFungible }])] false 1 1
    (world2.now + 3600)).map (·.2.txid) == .error .invalidAssignment
-- an out-of-band ACK for an unknown recipient
#guard (alice6.provideOutOfBandAck world2 aliceO "bcrt:utxob:x|y").map (·.2.2)
  == .error (.cannotProvideOutOfBandAck "no transfer found for the provided recipient ID")
-- one after the operation expired cannot complete the unreleased send
#guard (alice6.provideOutOfBandAck (world2.setTime (world2.now + 3601)) aliceO
    invoice.recipientId).map (·.2.2)
  == .error (.cannotProvideOutOfBandAck "transfer could not be completed")
-- a begun send is an operation a backup misses, a dry run is not
#guard begun.1.db.backupInfo.lastOperationTimestamp == world2.now &&
  (alice5.sendBegin world2 aliceO [(usdt, [toBob])] false 1 1 (world2.now + 3600)
    (dryRun := true)).map (·.1.db.backupInfo.lastOperationTimestamp)
    == .ok alice5.db.backupInfo.lastOperationTimestamp

/-! ## Donation -/

def donRecv : Wallet × ReceiveData :=
  received (bob1.blindReceive world2 none (.fungible 100) (world2.now + 86400))
def donBegun : Wallet × SendBeginResult :=
  (alice5.sendBegin world2 aliceO [(usdt, [{ toBob with recipientId := donRecv.2.recipientId, assignment := .fungible 100 }])]
    true 1 1 (world2.now + 3600)).toOption.get!
def donEnded : Wallet × World × OperationResult :=
  (donBegun.1.sendEnd world2 aliceO (donBegun.1.signed donBegun.2.psbt)).toOption.get!

-- a donation is broadcast at once and waits for confirmations
#guard donEnded.1.transferStatuses usdt |>.map (·.2.1) |>.contains .waitingConfirmations
#guard (donEnded.2.1.chain.witnessOrd donBegun.2.txid) == .tentative
-- the receiver sees the witness already on chain: no ACK round
#guard ((donRecv.1.provideOutOfBandConsignment (handOver donEnded.2.1 (sentOf donEnded)) bobO
    oobPath).map (·.2.2))
  == .ok [(donRecv.2.batchTransferIdx, ⟨some .waitingConfirmations, none⟩)]
def donIdx : Nat := ((donEnded.1.db.batchByTxid? donBegun.2.txid false).map (·.idx)).getD 0
/-- Alice after a block confirms the donation. -/
def donDone : Wallet × World × List (Nat × RefreshedTransfer) :=
  (donEnded.1.refresh { donEnded.2.1 with chain := donEnded.2.1.chain.mine } aliceO).toOption.get!
-- one confirmation settles it
#guard donDone.2.2.lookup donIdx == some ⟨some .settled, none⟩

/-! ## A donation its receiver broadcasts -/

/-- A second indexer of the chain, Alice's session going online with it. -/
def aliceIdxUrl : String := "ssl://alice.indexer:50002"
def wAI : World := world2.withIndexer aliceIdxUrl (.electrs .bitcoinRegtest)
def aliceAI : Wallet × Online × Result Unit := alice5.goOnline wAI (indexer := .electrum aliceIdxUrl)
def lostRecv : Wallet × ReceiveData :=
  received (bob1.blindReceive wAI none (.fungible 100) (wAI.now + 86400))
/-- Alice's donation to Bob, begun. -/
def lostBegun : Wallet × SendBeginResult :=
  (aliceAI.1.sendBegin wAI aliceAI.2.1
    [(usdt, [{ toBob with recipientId := lostRecv.2.recipientId, assignment := .fungible 100 }])]
    true 1 1 (wAI.now + 3600)).toOption.get!
def lostTx : Txid := lostBegun.2.psbt.txid
/-- Its end once Alice's indexer is gone: the step's result and the world it leaves. -/
def lostEnd : Result (Wallet × OperationResult) × World :=
  (lostBegun.1.sendEndStep (lostBegun.1.signed lostBegun.2.psbt).toOption.get!).run
    (wAI.dropIndexer aliceIdxUrl)
/-- The consignment the failed end kept in its directory. -/
def kept : Option Consignment := (lostEnd.2.filesOf alice5.walletDir).sentConsignmentAt? usdt lostTx
/-- The consignment path `list_transfers` gives for the donation in `world`. -/
def lostPath (world : World) : Option (Option String) :=
  ((lostBegun.1.listTransfers world (.id usdt)).toOption.bind fun l =>
    l.find? (·.txid == some lostTx)).map (·.consignmentPath)

-- the end fails broadcasting; the consignment it wrote stays in the operation's directory, where
-- `list_transfers` finds it, and the donation is not on chain
#guard lostEnd.1.map (·.2) == .error indexerGone
#guard kept.isSome && lostPath wAI == some none &&
  lostPath lostEnd.2 == some (some (lostBegun.1.sendConsignmentPath usdt lostTx))
#guard lostEnd.2.chain.witnessOrd lostTx == .archived
/-- Bob, on his own indexer, takes the kept consignment out of band. -/
def lostGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  (lostRecv.1.provideOutOfBandConsignment (handOver lostEnd.2 kept.get!) bobO
    oobPath).toOption.get!
-- he broadcasts the donation's transaction from the consignment: it waits for confirmations
#guard lostGot.2.2 == [(lostRecv.2.batchTransferIdx, ⟨some .waitingConfirmations, none⟩)] &&
  lostGot.2.1.chain.witnessOrd lostTx == .tentative

/-! ## Witness receive -/

def witRecv : Wallet × ReceiveData :=
  received (bob1.witnessReceive world2 none (.fungible 50) (world2.now + 86400))
def witBegun : Wallet × SendBeginResult :=
  (alice5.sendBegin world2 aliceO
    [(usdt, [{ recipientId := witRecv.2.recipientId, assignment := .fungible 50, witnessData := some ⟨1000, none⟩ }])]
    true 1 1 (world2.now + 3600)).toOption.get!
def witEnded : Wallet × World × OperationResult :=
  (witBegun.1.sendEnd world2 aliceO (witBegun.1.signed witBegun.2.psbt)).toOption.get!
def bobWit : Wallet × World × List (Nat × RefreshedTransfer) :=
  (witRecv.1.provideOutOfBandConsignment (handOver witEnded.2.1 (sentOf witEnded)) bobO
    oobPath).toOption.get!

-- the witness transaction pays Bob's address at output 1 (output 0 is the commitment)
#guard (witBegun.2.psbt.tx.outputs.map (·.value)).take 2 == [0, 1000]
-- Bob registers the new output as pending until it settles
#guard bobWit.2.2 == [(witRecv.2.batchTransferIdx, ⟨some .waitingConfirmations, none⟩)]
#guard (bobWit.1.db.txos.filter (·.pendingWitness)).length == 1
def witWorld : World := { bobWit.2.1 with chain := bobWit.2.1.chain.mine }
def bobWitDone : Wallet × World × List (Nat × RefreshedTransfer) :=
  (bobWit.1.refresh witWorld bobO).toOption.get!
#guard bobWitDone.1.assetBalance usdt == .ok ⟨50, 50, 50⟩
#guard (bobWitDone.1.db.txos.filter (·.pendingWitness)).length == 0
/-- Two witness receives of Bob paid by one transaction, the first expiring sooner. -/
def twoA : Wallet × ReceiveData :=
  received (bob1.witnessReceive world2 none (.fungible 50) (world2.now + 4000))
def twoB : Wallet × ReceiveData :=
  received (twoA.1.witnessReceive world2 none (.fungible 30) (world2.now + 86400))
def twoBegun : Wallet × SendBeginResult :=
  let to (d : ReceiveData) (n : UInt64) : Recipient :=
    { recipientId := d.recipientId, assignment := .fungible n
      witnessData := some ⟨1000, none⟩ }
  (alice5.sendBegin world2 aliceO [(usdt, [to twoA.2 50, to twoB.2 30])] false 1 1
    (world2.now + 3600)).toOption.get!
def twoEnded : Wallet × World × OperationResult :=
  (twoBegun.1.sendEnd world2 aliceO (twoBegun.1.signed twoBegun.2.psbt)).toOption.get!
def twoGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  let c := (sentOf twoEnded)
  (twoB.1.provideOutOfBandConsignment (handOver twoEnded.2.1 c) bobO oobPath).toOption.get!
/-- The outputs of the transaction that wait for their receive. -/
def waitingOuts (w : Wallet) : List UInt32 :=
  (w.db.txos.filter fun t => t.outpoint.txid == twoBegun.2.txid && t.pendingWitness).map
    (·.outpoint.vout)
-- both outputs wait for their receives
#guard waitingOuts twoGot.1 == [1, 2]
-- the first receive, failed once expired, frees its output only
#guard waitingOuts (twoGot.1.failTransfers (world2.setTime (world2.now + 50000)) bobO
  (some twoA.2.batchTransferIdx)).1 == [2]
-- Alice records the first recipient's ACK, given out of band; the send waits for the other one
#guard (twoEnded.1.provideOutOfBandAck twoEnded.2.1 aliceO twoA.2.recipientId).map
    (fun (w, _, t) => (t, (w.db.batchByTxid? twoBegun.2.txid false).map (·.status),
      (w.db.transfers.filter (·.recipientId == some twoA.2.recipientId)).map (·.ack)))
  == .ok (none, some .waitingCounterparty, [some true])

/-- The outputs of transaction `t` that wait for their receive. -/
def pendingOuts (w : Wallet) (t : Txid) : List UInt32 :=
  (w.db.txos.filter fun x => x.outpoint.txid == t && x.pendingWitness).map (·.outpoint.vout)
/-- A recipient paying `n` to a receive, out of band. -/
def toR (d : ReceiveData) (n : UInt64) : Recipient :=
  { recipientId := d.recipientId, assignment := .fungible n }
/-- Two witness receives of Bob paid by one donation, the second asking for 3 confirmations. -/
def conf1 : Wallet × ReceiveData :=
  received (bob1.witnessReceive world2 none (.fungible 50) (world2.now + 86400))
def conf3 : Wallet × ReceiveData :=
  received (conf1.1.witnessReceive world2 none (.fungible 30) (world2.now + 86400)
    (minConfirmations := 3))
def confBegun : Wallet × SendBeginResult :=
  let to (d : ReceiveData) (n : UInt64) : Recipient :=
    { toR d n with witnessData := some ⟨1000, none⟩ }
  (alice5.sendBegin world2 aliceO [(usdt, [to conf1.2 50, to conf3.2 30])] true 1 1
    (world2.now + 3600)).toOption.get!
def confEnded : Wallet × World × OperationResult :=
  (confBegun.1.sendEnd world2 aliceO (confBegun.1.signed confBegun.2.psbt)).toOption.get!
def confGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  let c := (sentOf confEnded)
  (conf3.1.provideOutOfBandConsignment (handOver confEnded.2.1 c) bobO oobPath).toOption.get!
def confDone : Wallet × World × List (Nat × RefreshedTransfer) :=
  (confGot.1.refresh { confGot.2.1 with chain := confGot.2.1.chain.mine } bobO).toOption.get!
-- both outputs wait for their receives
#guard pendingOuts confGot.1 confBegun.2.txid == [1, 2]
-- after a block the first receive settles and frees its own output only
#guard statusOf confDone.1 conf1.2.batchTransferIdx == some .settled &&
  statusOf confDone.1 conf3.2.batchTransferIdx == some .waitingConfirmations &&
  pendingOuts confDone.1 confBegun.2.txid == [2]
/-- The refusal of the first receive's consignment, after a colored fast sync showed BDK the
donation. -/
def confRefused : Result (Wallet × Option TransferStatus) :=
  let w := (confGot.1.fastSyncColored confGot.2.1).toOption.get!
  let b := (w.db.batch? conf1.2.batchTransferIdx).getD default
  let tr := ((w.db.incomingTransfer? b.idx).map (·.2)).getD default
  ((w.refuseConsignment b tr .outOfBand).exec confGot.2.1).1
-- a refusal frees the outputs BDK's graph shows paying the refused receive's script only
#guard confRefused.map (fun r => (pendingOuts r.1 confBegun.2.txid, r.2)) == .ok ([2], some .failed)

/-! ## A donated witness output on chain before its receive is refreshed -/

/-- A Bitcoin Core node, whose sync of either keychain applies whole blocks. -/
def coreUrl : String := "http://127.0.0.1:18443"
/-- `w` with the node at `coreUrl`. -/
def withCore (w : World) : World :=
  w.withIndexer coreUrl
    ⟨.bitcoind { rpcUsers := [("user", "default_password")] }, .bitcoinRegtest, false⟩
/-- Carol: a wallet without bitcoins, online through the node in the same world. -/
def carolOn : Wallet × Online × Result Unit :=
  (Wallet.create dataOf (keysOf "carol")).toOption.get!.goOnline (withCore world2)
    (indexer := .bitcoind coreUrl (.userPass "user" "default_password"))
def carolO : Online := carolOn.2.1
def carolRecv : Wallet × ReceiveData :=
  received (carolOn.1.witnessReceive (withCore world2) none (.fungible 66) (world2.now + 86400))
def carolBegun : Wallet × SendBeginResult :=
  let r : Recipient := { recipientId := carolRecv.2.recipientId, assignment := .fungible 66
                         witnessData := some ⟨1000, none⟩ }
  (alice5.sendBegin world2 aliceO [(usdt, [r])] true 1 1 (world2.now + 3600)).toOption.get!
def carolEnded : Wallet × World × OperationResult :=
  (carolBegun.1.sendEnd world2 aliceO (carolBegun.1.signed carolBegun.2.psbt)).toOption.get!
/-- The donation mined before Carol takes its consignment. -/
def carolWorld : World := withCore { carolEnded.2.1 with chain := carolEnded.2.1.chain.mine }
-- Carol's DB knows nothing of the witness output yet, while the vanilla sync `send_btc` runs
-- finds it in the node's block
#guard carolRecv.1.db.txos.all (·.outpoint.txid != carolBegun.2.txid)
#guard (carolRecv.1.fastSyncVanilla carolWorld).map (fun w =>
    (w.localUnspents.filter (·.outpoint.txid == carolBegun.2.txid)).map (·.keychain))
  == .ok [.external]
-- with no vanilla bitcoins, sending some fails without touching the colored witness output
#guard carolRecv.1.sendBtc carolWorld carolO payee 500 1
  matches .error (.insufficientBitcoins _ 0)
-- Carol takes the consignment and refreshes: the donation settles on the unspent output
def carolGot : Wallet × World × List (Nat × RefreshedTransfer) :=
  let c := (sentOf carolEnded)
  (carolRecv.1.provideOutOfBandConsignment (handOver carolWorld c) carolO oobPath).toOption.get!
def carolDone : Wallet × World × List (Nat × RefreshedTransfer) :=
  (carolGot.1.refresh carolGot.2.1 carolO).toOption.get!
#guard carolDone.2.2 == [(carolRecv.2.batchTransferIdx, ⟨some .settled, none⟩)]
#guard ((carolDone.1.listUnspents).filter
    (·.utxo.outpoint.txid == carolBegun.2.txid)).map
      (fun u => (u.utxo.btcAmount, u.rgbAllocations))
  == [(1000, [⟨some usdt, .fungible 66, true⟩])]

/-! ## Inputs and change slots -/

/-- Bob's second blind receive, on another UTXO of his. -/
def recv2 : Wallet × ReceiveData :=
  received (bob2.blindReceive world2 none (.fungible 100) (world2.now + 86400))
/-- Alice with a single colored UTXO, holding AAA 1000, then BBB 500 too. -/
def single : Wallet × World × Nat :=
  (alice2.createUtxos world0 onl false (num := some 1)).toOption.get!
def wSingle : World := { single.2.1 with chain := single.2.1.chain.mine, now := world2.now }
def onlyA : Wallet × AssetNIA :=
  (single.1.issueAssetNia wSingle.now "AAA" "A" 0 [1000]).toOption.get!
def withB : Wallet × AssetNIA :=
  (onlyA.1.issueAssetNia wSingle.now "BBB" "B" 0 [500]).toOption.get!
def aaa : String := onlyA.2.assetId
/-- A send of `n` of AAA, plus 100 of BBB with `withBbb`, at fee rate `fee`. -/
def sendSingle (w : Wallet) (n : UInt64) (withBbb : Bool) (fee : Nat := 1) :
    Result (Wallet × SendBeginResult) :=
  w.sendBegin wSingle onl
    ([(aaa, [toR invoice n])] ++ if withBbb then [(withB.2.assetId, [toR recv2.2 100])] else [])
    false
    fee 1 (wSingle.now + 3600)
-- the UTXO selected for one asset counts for the next one: both assets are spent from it
#guard (sendSingle withB.1 100 true).map (·.2.psbt.inputs.length) == .ok 1
-- all of AAA at a fee rate leaving the bitcoin change as dust: no allocation needs a change slot
#guard (sendSingle onlyA.1 1000 false 5).map (·.2.psbt.tx.outputs.length) == .ok 1
-- with BBB on the UTXO too, BBB moves to change and finds no slot
#guard (sendSingle withB.1 1000 false 5).map (·.2.txid) == .error .insufficientAllocationSlots
/-- Alice with two colored UTXOs: AAA 600 and BBB 900 on one, BBB 500 on the other. -/
def pair : Wallet × World × Nat :=
  (alice2.createUtxos world0 onl false (num := some 2)).toOption.get!
def wPair : World := { pair.2.1 with chain := pair.2.1.chain.mine, now := world2.now }
def pairA : Wallet × AssetNIA := (pair.1.issueAssetNia wPair.now "AAA" "A" 0 [600]).toOption.get!
def pairB : Wallet × AssetNIA :=
  (pairA.1.issueAssetNia wPair.now "BBB" "B" 0 [500, 900]).toOption.get!
def pairSend : Wallet × SendBeginResult :=
  (pairB.1.sendBegin wPair onl
    [(pairA.2.assetId, [toR invoice 100]), (pairB.2.assetId, [toR recv2.2 100])]
    false 1 1 (wPair.now + 3600)).toOption.get!
-- each asset's transitions spend the inputs selected for it: BBB spends its 500, its 900 on the
-- input selected for AAA moves along by a transition of its own
#guard (((opOf pairSend.1 pairSend.2.txid).changes.filter (·.1 == pairB.2.assetId)).map (·.2.1))
    == [.fungible 400] &&
  (opOf pairSend.1 pairSend.2.txid).extra.map (fun e => (e.1, e.2.2.1))
    == [(pairB.2.assetId, .fungible 900)]
-- the send lists its change, not what moves along, which is recorded apart, not user-driven
#guard ((pairSend.1.listTransfers wPair (.id pairB.2.assetId)).map fun l =>
    (l.filter (·.kind == .send)).map (·.assignments)) == .ok [[.fungible 400]] &&
  (pairSend.1.db.assetTransfers.filter fun a => !a.userDriven).map (·.assetId)
    == [some pairB.2.assetId]
/-- That wallet after a donation of BBB 100, settled, at a fee rate leaving the bitcoin change as
dust. -/
def pairDonated : Wallet × World :=
  let (w, op) := (pairB.1.sendBegin wPair onl [(pairB.2.assetId, [toR recv2.2 100])] true 5 1
    (wPair.now + 3600)).toOption.get!
  let (w, world, _) := (w.sendEnd wPair onl (w.signed op.psbt)).toOption.get!
  let world := { world with chain := world.chain.mine }
  ((w.refresh world onl).toOption.get!.1, world)
-- its 400 of change went to the UTXO holding AAA 600 and BBB 900, the only one left
#guard (pairDonated.1.unspents.map fun (_, l, _) => l.map (·.assignment))
  == [[.fungible 600, .fungible 900, .fungible 400]]
/-- A send of BBB 300 from that UTXO. -/
def pairSend2 : PendingOp :=
  let b := (pairDonated.1.sendBegin pairDonated.2 onl [(pairB.2.assetId, [toR invoice 300])] false
    1 1 (pairDonated.2.now + 3600)).toOption.get!
  opOf b.1 b.2.txid
-- the 400 covers it and is spent; the 900 of the asset on the same input moves along
#guard pairSend2.tx.inputs.length == 1 &&
  (pairSend2.spent.filter (·.1 == pairB.2.assetId)).map (·.2.2) == [.fungible 400] &&
  (pairSend2.changes.filter (·.1 == pairB.2.assetId)).map (·.2.1) == [.fungible 100] &&
  (pairSend2.extra.filter (·.1 == pairB.2.assetId)).map (·.2.2.1) == [.fungible 900]
/-- Bob's receive on a wallet whose UTXOs hold at most `n` allocations each: two UTXOs with AAA
600 and BBB 10 on one, AAA 400 and CCC 10 on the other. -/
def capped (n : Nat) : Wallet × String :=
  let w0 := (Wallet.create { dataOf with maxAllocationsPerUtxo := n } (keysOf "erin")).toOption.get!
  let (addr, w1) := w0.getAddress world0.now
  let world := { world0 with chain := (world0.chain.fund (scriptOf addr) 100000 5).1 }
  let (w2, o, _) := w1.goOnline world
  let (w3, world', _) := (w2.createUtxos world o false (num := some 2)).toOption.get!
  let now := world'.now
  let (w4, a) := (w3.issueAssetNia now "AAA" "A" 0 [600, 400]).toOption.get!
  let w5 := ((w4.issueAssetNia now "BBB" "B" 0 [10]).toOption.get!.1.issueAssetNia now "CCC" "C" 0
    [10]).toOption.get!.1
  (w5, a.assetId)
/-- A send of AAA 900, spending both UTXOs, in the wallet `capped n`. -/
def cappedSend (n : Nat) : Result Txid :=
  let (w, a) := capped n
  (w.sendBegin world2 ⟨w.onlineId.getD 0⟩ [(a, [toR invoice 900])] false 1 1
    (world2.now + 3600)).map (·.2.txid)
-- each allocation of the change takes a slot: the bitcoin change output takes AAA's change and
-- BBB, then CCC finds none with two slots per UTXO, and fits with three
#guard cappedSend 2 == .error .insufficientAllocationSlots && cappedSend 3 matches .ok _
/-- A send paying a witness output of 900 sats: its input of 1000 sats needs an empty UTXO for
the fee. -/
def feeSend (w : Wallet) : Wallet × SendBeginResult :=
  let r : Recipient := { toR witRecv.2 50 with witnessData := some ⟨900, none⟩ }
  (w.sendBegin world2 aliceO [(usdt, [r])] false 1 1 (world2.now + 3600)).toOption.get!
/-- The outpoints a prepared operation spends. -/
def spends (r : SendBeginResult) : List Outpoint := r.psbt.tx.inputs.map (·.prevout)
def feeFirst : Wallet × SendBeginResult := feeSend alice5
def feeSecond : Wallet × SendBeginResult := feeSend feeFirst.1
-- the first send reserves its inputs, the empty one too: the second one pays its fee with another
-- one, and of the empty UTXOs left only the one not reserved can take its change
#guard (spends feeFirst.2).map (·.vout) == [1, 4] &&
  (spends feeSecond.2).all (!(spends feeFirst.2).contains ·) &&
  (feeFirst.1.changeUtxos (spends feeSecond.2) (some world2.now)).map (·.1.outpoint.vout) == [2]
/-- Alice's own witness receive, paid by her donation. -/
def selfRecv : Wallet × ReceiveData :=
  received (alice5.witnessReceive world2 none (.fungible 100) (world2.now + 86400))
def selfSend : Wallet × SendBeginResult :=
  let r : Recipient := { toR selfRecv.2 100 with witnessData := some ⟨1000, none⟩ }
  (selfRecv.1.sendBegin world2 aliceO [(usdt, [r])] true 1 1 (world2.now + 3600)).toOption.get!
-- the payment to her own address is not her change: the only change is on the bitcoin change
#guard (selfSend.1.db.colorings.filter (·.type == .change)).map
    (fun c => (c.assignment, (selfSend.1.db.txoByIdx? c.txoIdx).map (·.outpoint)))
  == [(.fungible 300,
    (opOf selfSend.1 selfSend.2.txid).btcChange.map fun (v, _) => selfSend.2.psbt.tx.outpoint v)]
/-- The inputs and assignments `select_rgb_inputs` takes in wallet `w` for asset `a`. -/
def picked (w : Wallet) (a : String) (need : AssignmentsCollection) (max : Nat := Bound.u16) :
    Result (List UInt32 × AssignmentsCollection) :=
  (Wallet.selectInputs a need w.inputUnspents {} max).map fun (s, _) =>
    (s.inputs.map (·.outpoint.vout), s.collected)
/-- An IFA asset with inflation rights 60 and 30 on outputs 1 and 2. -/
def rights : Wallet × AssetIFA :=
  (alice3.issueAssetIfa world1.now "TWO" "Two" 0 [100] [60, 30]).toOption.get!
-- inflation is selected by its amount, smaller first
#guard picked rights.1 rights.2.assetId { inflation := 20 } == .ok ([2], { inflation := 30 })
/-- An NIA asset of 10, 20 and 300 on outputs 0, 1 and 2. -/
def thirds : Wallet × AssetNIA :=
  (alice3.issueAssetNia world1.now "TRI" "Three" 0 [10, 20, 300]).toOption.get!
-- the smaller UTXOs first; a UTXO taking an asset past the allocations an operation can spend is
-- skipped, and the selection then starts again from the largest
#guard picked thirds.1 thirds.2.assetId { fungible := 300 }
    == .ok ([0, 1, 2], { fungible := 330 }) &&
  picked thirds.1 thirds.2.assetId { fungible := 300 } 2 == .ok ([2], { fungible := 300 }) &&
  picked thirds.1 thirds.2.assetId { fungible := 310 } 2 == .ok ([2, 1], { fungible := 320 })
-- nor can the inputs take an asset past `u64::MAX`
#guard (({ allocations := [("a", 1, Bound.u64)] } : Wallet.SelectedInputs).select default
  [⟨some "a", .fungible 1, .settled, true, false⟩] 10).isNone

/-! ## Failing and deleting -/

-- a pending receive cannot be deleted; once expired it can be failed, then deleted
#guard (bob2.deleteTransfers world2.now (some invoice.batchTransferIdx)).map (·.2) == .error .cannotDeleteBatchTransfer
def late : World := { world2 with now := world2.now + 86400 + 1 }
def bobFailed : Wallet × World × Result Bool := bob2.failTransfers late bobO
#guard bobFailed.2.2 == .ok true && statusOf bobFailed.1 invoice.batchTransferIdx == some .failed
-- the reserved slot is free again
#guard ((bobFailed.1.listUnspents).filter (·.pendingBlinded == 1)).length == 0
#guard ((bobFailed.1.deleteTransfers late.now (some invoice.batchTransferIdx)).map fun (w, d) =>
  (d, statusOf w invoice.batchTransferIdx)) == .ok (true, none)
-- a settled transfer cannot be failed
#guard (bobDone.1.failTransfers world3 bobO (some invoice.batchTransferIdx)).2.2
  == .error .cannotFailBatchTransfer
/-- Bob's witness receive after `fail_transfers` at `t`, given its index or not. -/
def witFailed (t : Nat) (withIndex : Bool) : Wallet × World × Result Bool :=
  witRecv.1.failTransfers (world2.setTime t) bobO
    (if withIndex then some witRecv.2.batchTransferIdx else none)
/-- Whether that call fails it. -/
def witFails (t : Nat) (withIndex : Bool) : Bool :=
  let r := witFailed t withIndex
  r.2.2 == .ok true && statusOf r.1 witRecv.2.batchTransferIdx == some .failed
-- a receive without a retention deadline, as this one out of band, fails with its index at any
-- time, even a day after its expiration, and without it once expired, with no clock skew margin
#guard (witRecv.1.db.batch? witRecv.2.batchTransferIdx).map (·.retentionDeadline) == some none
#guard witFails world2.now true && witFails (world2.now + 2 * 86400) true &&
  (witFailed (world2.now + 86400) false).2.2 == .ok false && witFails (world2.now + 86400 + 1) false
def begunIdx : Nat := ((begun.1.db.batchByTxid? begun.2.txid false).map (·.idx)).getD 0
-- a send waiting for its ACK out of band has nothing registered on a sender proxy: with its index
-- it fails, with nothing to revoke
def aliceFailed : Wallet × World × Result Bool := alice6.failTransfers world2 aliceO (some begunIdx)
#guard (alice6.db.transfersOfBatch begunIdx).all (fun t => (alice6.db.senderProxyOf? t.idx).isNone)
#guard aliceFailed.2.2 == .ok true && statusOf aliceFailed.1 begunIdx == some .failed
/-- A send of all of the asset: no RGB change, its bitcoin change registered before broadcast. -/
def sendAll : Wallet × SendBeginResult :=
  (alice5.sendBegin world2 aliceO [(usdt, [{ toBob with assignment := .fungible 1000 }])] false 1 1
    (world2.now + 3600)).toOption.get!
def sendAllIdx : Nat := ((sendAll.1.db.batchByTxid? sendAll.2.txid false).map (·.idx)).getD 0
def sendAllFailed : Wallet × World × Result Bool :=
  sendAll.1.failTransfers world2 aliceO (some sendAllIdx)
/-- Whether a wallet keeps a row of an output of that send's transaction. -/
def keepsSendAllOut (w : Wallet) : Bool := w.db.txos.any (·.outpoint.txid == sendAll.2.txid)
-- failed, it keeps the change output's row; deleted, the row goes with it
#guard sendAllFailed.2.2 == .ok true && keepsSendAllOut sendAllFailed.1 &&
  (sendAllFailed.1.deleteTransfers world2.now (some sendAllIdx)).map (keepsSendAllOut ·.1)
    == .ok false
/-- The status of that send after `fail_transfers` without an index, `secs` after its expiration. -/
def sendAllAfter (secs : Nat) : Option TransferStatus :=
  statusOf (sendAll.1.failTransfers (world2.setTime (world2.now + 3600 + secs)) aliceO).1 sendAllIdx
-- without an index it fails only once expired past the clock skew margin
#guard (sendAll.1.failTransfers world2 aliceO).2.2 == .ok false &&
  sendAllAfter proxyClockSkewMarginSecs == some .initiated &&
  sendAllAfter (proxyClockSkewMarginSecs + 1) == some .failed
-- its failed input colorings are not listed, the settled issuance allocations are; the change
-- output, registered before broadcast, is listed as not existing
#guard ((sendAllFailed.1.listUnspents).flatMap (·.rgbAllocations)).map
  (fun a => (a.assignment, a.settled)) == [(.fungible 600, true), (.fungible 400, true)]
#guard ((sendAllFailed.1.listUnspents).filter fun u =>
  u.utxo.colorable && !u.utxo.exists_).map (·.utxo.derivationIndex) == [none]

/-! ## The paths taken are allowed by the status machine -/

-- Bob's blind receive: created, ACKed out of band, settled
#guard follows invoice.batchTransferIdx [bob2, bob3, bobDone.1]
  [.waitingCounterparty, .waitingBroadcast, .settled]
-- Alice's send: initiated by begin, waiting for the ACK, broadcast, settled
#guard follows begunIdx [begun.1, alice6, alice7, aliceDone.1]
  [.initiated, .waitingCounterparty, .waitingConfirmations, .settled]
-- the donation and the witness receive
#guard follows donIdx [donBegun.1, donEnded.1, donDone.1]
  [.initiated, .waitingConfirmations, .settled]
#guard follows witRecv.2.batchTransferIdx [witRecv.1, bobWit.1, bobWitDone.1]
  [.waitingCounterparty, .waitingConfirmations, .settled]
-- the expired receive failed by `fail_transfers`
#guard follows invoice.batchTransferIdx [bob2, bobFailed.1] [.waitingCounterparty, .failed]
-- the witness receive failed with its index after its expiration, the send waiting for its ACK
#guard follows witRecv.2.batchTransferIdx [witRecv.1, (witFailed (world2.now + 2 * 86400) true).1]
    [.waitingCounterparty, .failed] &&
  follows begunIdx [begun.1, alice6, aliceFailed.1] [.initiated, .waitingCounterparty, .failed]
-- a path the wallets did not take fails the check, even one the table allows
#guard !follows invoice.batchTransferIdx [bob2, bob3, bobDone.1]
  [.waitingCounterparty, .waitingConfirmations, .settled]
-- an out-of-band ACK never fails a send: one that would fail the batch makes the call fail
#guard !(outgoingEdges.any fun e => e.trigger == .outOfBand && e.dst == .failed)
-- and paths rgb-lib never takes
#guard !validPath true [.waitingCounterparty, .settled]
#guard !validPath false [.settled, .failed]
#guard !validPath true [.initiated]

/-! ## Wallet invariants -/

-- the invariant checks refuse each rule broken by hand: a status change the status machine lacks,
-- a fresh index already taken, a row twice, an incoming batch without its transfer or with two, a
-- reservation for a settled outgoing batch or for an incoming one, a UTXO over its allocation
-- slots, a settled allocation the stash lacks
#guard bobDone.1.broken == []
#guard ({ bobDone.1 with db := { bobDone.1.db with statusLog := bobDone.1.db.statusLog ++
    [({ batch := 1, incoming := true, src := some .settled, dst := .settled } : StatusChange)] } }
  ).broken == ["statusLog"]
#guard ({ bobDone.1 with db := { bobDone.1.db with next := 1 } }).broken == ["keys"]
#guard ({ bobDone.1 with db := { bobDone.1.db with
    assets := bobDone.1.db.assets ++ bobDone.1.db.assets } }).broken == ["keys"]
#guard ({ bobDone.1 with db := { bobDone.1.db with transfers := [] } }).broken == ["incomingShape"]
/-- The wallet with its first transfer copied under a fresh index. -/
def withSecondTransfer (w : Wallet) : Wallet :=
  let d := w.db
  let copy := (d.transfers.take 1).map fun t => { t with idx := d.next }
  { w with db := { d with transfers := d.transfers ++ copy, next := d.next + 1 } }
#guard (withSecondTransfer bobDone.1).broken == ["incomingShape"]
/-- Alice's send, settled. -/
def aliceSend : Option Nat :=
  (aliceDone.1.db.batchByTxid? begun.2.txid false).map DbBatchTransfer.idx
#guard ({ aliceDone.1 with db := { aliceDone.1.db with reserved :=
    [⟨⟨default, 0⟩, none, aliceSend⟩] } }).broken == ["reservations"]
#guard ({ bob2 with db := { bob2.db with
    reserved := [⟨⟨default, 0⟩, none, some recv.2.batchTransferIdx⟩] } }).broken == ["reservations"]
#guard ({ bobDone.1 with data := { bobDone.1.data with maxAllocationsPerUtxo := 0 } }).broken
  == ["utxoSlots"]
#guard ({ bobDone.1 with stock := { bobDone.1.stock with allocs := [] } }).broken == ["stashBacked"]
/-- Bob's database with allocations `held` of his received asset on an unspent UTXO holding none. -/
def withHeld (held : List Assignment) : Db :=
  let d := bobDone.1.db
  let c := (d.colorings.find? (·.type == .receive)).getD default
  let free := (d.txos.find? fun t => !t.spent && !d.colorings.any (·.txoIdx == t.idx)).getD default
  let more := held.zipIdx.map fun (a, i) =>
    { c with idx := d.next + i, txoIdx := free.idx, assignment := a }
  { d with colorings := d.colorings ++ more, next := d.next + held.length }
/-- The slots of `withHeld held` with more than `u16::MAX` allowed per UTXO. -/
def slotsWith (held : List Assignment) : Bool := (withHeld held).utxoSlotsOk (Bound.u16 + 2)
-- each per-asset limit alone breaks a UTXO's slots: `u16::MAX` allocations of an asset,
-- `u64::MAX` of its amount, one mint right
#guard (withHeld []).txos.any fun t => !t.spent && !(withHeld []).colorings.any (·.txoIdx == t.idx)
#guard slotsWith (List.replicate maxUtxoAssetAllocations (.fungible 1)) &&
  !slotsWith (List.replicate (maxUtxoAssetAllocations + 1) (.fungible 1))
#guard slotsWith [.fungible (UInt64.ofNat Bound.u64)] &&
  !slotsWith [.fungible (UInt64.ofNat Bound.u64), .fungible 1]
#guard slotsWith [.mintRight, .fungible 1] && !slotsWith [.mintRight, .mintRight]
-- a consignment kept under another operation's txid: its witness is neither on chain nor that
-- operation's, and its receiver refuses it
#guard (({ ended.2.1 with files := ended.2.1.files.map fun (d, f) =>
    (d, { f with sent := f.sent.map fun (_, cs) => (default, cs) }) } : World).refusedSent.map
      (·.2.2)) == [usdt]

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.TransferScenario
