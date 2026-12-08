import Rgb.Examples.Mint
import Rgb.Examples.Operations2

/-!
# Scenario: transfers as `list_transfers` shows them

Filters and scopes over the wallets of the other scenarios, then what a listing takes from the
wallet's proxies and files: the recipient proxies and the one the consignment went through, the
sender proxy, the invoice, and the consignment and PSBT paths through begins, ends, downloads, a
failed refresh and an out-of-band handover.
-/

namespace Rgb.Examples.ListTransfersScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Examples.ProxyTransferScenario Rgb.Examples.IfaOperations Rgb.Examples.MintScenario

/-- Each scope a transfer of the full listing names cuts the listing of every filter
(`check_scopes_match_all`). -/
def scopesMatchAll (w : Wallet) (world : World) (filters : List AssetFilter) : Bool :=
  let all := (w.listTransfers world .anyOrNone).toOption.getD []
  let scopes := (all.flatMap fun t => TransferScope.batchTransfer t.batchTransferIdx ::
    (t.txid.map fun x => TransferScope.txid (toString x)).toList).eraseDups
  filters.all fun f =>
    let full := (w.listTransfers world f).toOption.getD []
    scopes.all fun s => w.listTransfers world f s ==
      .ok (full.filter fun t => s.admits t.batchTransferIdx (t.txid.map toString))

/-- Kind, status, proxies (URL and used), sender proxy, invoice, consignment and PSBT paths. -/
def brief (r : Result (List TransferView)) :=
  r.map (·.map fun t => (t.kind, t.status, t.transportEndpoints.map fun e => (e.endpoint, e.used),
    t.senderTransportEndpoint, t.invoiceString, t.consignmentPath, t.psbtPath))

/-- The directory of Alice's operation of `txid`. -/
def aliceTx (txid : Txid) : String := s!"/data/{alice5.fingerprint}/transfers/{txid}"
/-- Where Bob keeps the consignment of the receive of `d`, named after its recipient id. -/
def rcvPath (d : ReceiveData) : String :=
  s!"/data/{bob1.fingerprint}/transfers/{Wallet.normalizeRecipientId d.recipientId}/rcv_compose.rgb"
/-- A send of BBB 300 whose input carries AAA, which moves along. -/
def ps2 : Wallet × SendBeginResult :=
  (pairDonated.1.sendBegin pairDonated.2 onl [(pairB.2.assetId, [toR invoice 300])] false 1 1
    (pairDonated.2.now + 3600)).toOption.get!

/-! ## Filters and scopes -/

-- the filter's asset is checked first, then the scope's batch; an unknown TXID gives nothing
#guard [TransferScope.batchTransfer 999, .txid "00"].all fun s =>
  bob1.listTransfers world2 (.id "rgb:none") s == .error (.assetNotFound "rgb:none")
#guard [AssetFilter.anyOrNone, .none].all fun f =>
  bob1.listTransfers world2 f (.batchTransfer 999) == .error (.batchTransferNotFound 999)
#guard bob1.listTransfers world2 .anyOrNone (.txid "00") == .ok []
-- a receive of any asset is listed under no asset until its consignment names one
#guard (bobR.listTransfers wR .none).map (·.length) == .ok 1 &&
  (bobRef.1.listTransfers bobRef.2.1 .none).map (·.length) == .ok 0 &&
  (bobRef.1.listTransfers bobRef.2.1 (.id usdt)).map (·.map (·.kind)) == .ok [.receiveBlind]
-- a TXID scope keeps the transfers of each of its batches: both assets of a send, both receives
-- one transaction pays
#guard (pairSend.1.listTransfers wPair .anyOrNone (.txid (toString pairSend.2.txid))).map
  (·.length) == .ok 2
#guard (pairSend.1.listTransfers wPair (.id pairA.2.assetId) (.txid (toString pairSend.2.txid))).map
  (·.length) == .ok 1
#guard (bobB.1.listTransfers bobB.2.1 .anyOrNone (.txid (toString begunB.2.txid))).map
  (·.map (·.batchTransferIdx)) == .ok [rb1.2.2.batchTransferIdx, rb2.2.2.batchTransferIdx]
#guard linked.1.listTransfers linked.2.1 (.id kid) (.txid (toString burned.2.2.txid)) == .ok []
-- AAA moving along with the send of BBB is not user-driven: no transfer of AAA is listed
#guard [(AssetFilter.anyOrNone, 1), (.id pairA.2.assetId, 0)].all fun (f, n) =>
  let b := ProxyTransferScenario.batchOf ps2.1 ps2.2.txid
  (ps2.1.listTransfers pairDonated.2 f (.batchTransfer b)).map (·.length) == .ok n
#guard (ps2.1.listTransfers pairDonated.2 (.id pairA.2.assetId) (.txid (toString ps2.2.txid))).map
  (·.length) == .ok 0
-- every scope cuts the full listing
#guard scopesMatchAll aliceP wS [.anyOrNone, .none, .id usdt] &&
  scopesMatchAll bobRef.1 bobRef.2.1 [.anyOrNone, .none, .id usdt] &&
  scopesMatchAll bobB.1 bobB.2.1 [.anyOrNone, .none, .id usdt] &&
  scopesMatchAll bobQ.1 bobQ.2.1 [.anyOrNone, .none, .id usdt]
#guard scopesMatchAll ps2.1 pairDonated.2
  [.anyOrNone, .none, .id pairA.2.assetId, .id pairB.2.assetId]

/-! ## Proxies, invoices and files -/

-- a receive through the proxy: its invoice and unused proxy; no consignment yet
#guard brief (bobR.listTransfers wR .anyOrNone)
  == .ok [(.receiveBlind, .waitingCounterparty, [(url, false)], none, some inv1.invoice, none,
    none)]
-- the begin saves the recipient's proxy and the sender proxy and writes the PSBT
#guard brief (begunP.1.listTransfers wR (.id usdt) (.txid (toString begunP.2.txid)))
  == .ok [(.send, .initiated, [(url, false)], some url, none, none,
    some s!"{aliceTx begunP.2.txid}/unsigned.psbt")]
-- the end posts through the proxy and writes the consignment
#guard (aliceP.listTransfers wS (.id usdt) (.batchTransfer sendIdx)).map (·.map fun t =>
    (t.transportEndpoints, t.senderTransportEndpoint, t.consignmentPath))
  == .ok [([{ endpoint := url, used := true }], some url,
    some s!"{aliceTx begunP.2.txid}/{usdt.replace assetIdPrefix ""}/consignment_out.rgb")]
-- the recipient marks the proxy it downloaded from and keeps the sender proxy and the file
#guard brief (bobRef.1.listTransfers bobRef.2.1 .anyOrNone (.batchTransfer inv1.batchTransferIdx))
  == .ok [(.receiveBlind, .waitingConfirmations, [(url, true)], some url, some inv1.invoice,
    some (rcvPath inv1), none)]
#guard (bobD.1.listTransfers bobD.2.1 .anyOrNone (.batchTransfer inv1.batchTransferIdx)).map
    (·.map fun t => (t.status, t.senderTransportEndpoint, t.transportEndpoints.map (·.used)))
  == .ok [(.waitingConfirmations, some url, [true])]
-- a refresh failing after the download rolls back the rows and keeps the file
#guard brief (bobNoSender.1.listTransfers bobNoSender.2.1 .anyOrNone
    (.batchTransfer inv1.batchTransferIdx))
  == .ok [(.receiveBlind, .waitingCounterparty, [(url, false)], none, some inv1.invoice,
    some (rcvPath inv1), none)]
#guard (bobNoSender.1.listTransfers wR .anyOrNone (.batchTransfer inv1.batchTransferIdx)).map
  (·.map (·.consignmentPath)) == .ok [none]
-- with the first proxy draining, the second one takes the consignment
#guard ((begunTwo.1.sendEnd (withServer rTwo.2.1 ((proxyOf rTwo.2.1).configure fun c =>
    { c with draining := true })) aliceO (begunTwo.1.signed begunTwo.2.psbt)).bind
    fun (a, world, _) =>
    a.listTransfers world .anyOrNone (.txid (toString begunTwo.2.txid))).map (·.map fun t =>
      (t.transportEndpoints.map fun e => (e.endpoint, e.used), t.senderTransportEndpoint))
  == .ok [([(url, false), (shortUrl, true)], some sndUrl)]
-- out of band: no proxies; the handed-over consignment is copied to the receive's path
#guard brief (bob2.listTransfers world2 .anyOrNone (.batchTransfer invoice.batchTransferIdx))
  == .ok [(.receiveBlind, .waitingCounterparty, [], none, some invoice.invoice, none, none)]
#guard brief (TransferScenario.bob3.listTransfers bobGot.2.1 .anyOrNone
    (.batchTransfer invoice.batchTransferIdx))
  == .ok [(.receiveBlind, .waitingBroadcast, [], none, some invoice.invoice, some (rcvPath invoice),
    none)]
-- a sender to an out-of-band recipient saves no sender proxy
#guard brief (alice6.listTransfers TransferScenario.ended.2.1 (.id usdt)
    (.txid (toString begun.2.txid)))
  == .ok [(.send, .waitingCounterparty, [], none, none,
    some s!"{aliceTx begun.2.txid}/{usdt.replace assetIdPrefix ""}/consignment_out.rgb",
    some s!"{aliceTx begun.2.txid}/unsigned.psbt")]
-- an issuance shows its contract
#guard brief (alice5.listTransfers world2 (.id usdt))
  == .ok [(.issuance, .settled, [], none, none,
    some s!"/data/{alice5.fingerprint}/assets/{usdt}.rgb", none)]
-- each transfer to a reusable invoice keeps its invoice, proxy and consignment of its own
#guard (bobQ.1.listTransfers bobQ.2.1 .anyOrNone).map (·.map fun t =>
    (t.invoiceString, t.consignmentPath.isSome, t.transportEndpoints.map (·.used)))
  == .ok [(some rq.2.2.invoice, true, [true]), (some rq.2.2.invoice, true, [true])]
#guard (bobQ.1.listTransfers bobQ.2.1 .anyOrNone).map (fun l =>
    (l.map (·.consignmentPath)).eraseDups.length) == .ok 2
-- a witness receive: the UTXO it got and its consignment
#guard (bobW.1.listTransfers bobW.2.1 .anyOrNone (.batchTransfer rw.2.2.batchTransferIdx)).map
    (·.map fun t => (t.kind, t.receiveUtxo, t.consignmentPath.isSome))
  == .ok [(.receiveWitness, some ⟨begunW.2.txid, 1⟩, true)]

/-! ## Operations -/

-- an inflation never has a consignment; its begin writes the PSBT
#guard brief (infBegun.1.listTransfers w0 (.id inf) (.batchTransfer infBegunIdx))
  == .ok [(.inflation, .initiated, [], none, none, none,
    some s!"{aliceTx infBegun.2.txid}/unsigned.psbt")]
-- a burn's consignment is written at its end
#guard (burnBegun.1.listTransfers w1 (.id inf) (.batchTransfer (IfaOperations.batchOf burnBegun.1
    burnBegun.2.txid))).map (·.map fun t => (t.kind, t.consignmentPath, t.psbtPath.isSome))
  == .ok [(.burn, none, true)]
#guard (burnEnded.bind fun (w, world, r) =>
    w.listTransfers world (.id inf) (.batchTransfer r.batchTransferIdx)).map (·.map fun t =>
      (t.consignmentPath, t.psbtPath.isSome, t.recipientId, t.receiveUtxo))
  == .ok [(some s!"{aliceTx burnBegun.2.txid}/{inf.replace assetIdPrefix ""}/consignment_out.rgb",
    true, none, none)]
-- a dry-run begin writes the PSBT, the end the consignment
#guard (linkDryEnded.bind fun (w, world, r) =>
    w.listTransfers world .anyOrNone (.batchTransfer r.batchTransferIdx)).map (·.map fun t =>
      (t.kind, t.consignmentPath.isSome, t.psbtPath.isSome))
  == .ok [(.link, true, true)]
-- kind, consignment, PSBT, received UTXO and change of each operation of the asset
#guard (linked.1.listTransfers linked.2.1 (.id inf)).map (·.map fun t =>
    (t.kind, t.consignmentPath.isSome, t.psbtPath.isSome, t.receiveUtxo.isSome,
      t.changeUtxos.length))
  == .ok [(.issuance, true, false, false, 0), (.inflation, false, true, true, 1),
    (.burn, true, true, false, 1), (.link, true, true, false, 0)]
-- a mint writes its consignment at the begin and posts it from a copy of its recipient: the
-- saved proxy stays unused
#guard (aliceB1.listTransfers wm2 (.id bfa) (.batchTransfer mintIdx)).map (·.map fun t =>
    (t.kind, t.status, t.consignmentPath.isSome, t.psbtPath.isSome,
      t.transportEndpoints.map fun e => (e.endpoint, e.used), t.senderTransportEndpoint,
      t.changeUtxos, t.receiveUtxo, t.recipientId.isSome))
  == .ok [(.mint, .initiated, true, true, [(url, false)], some url, [], none, true)]

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.ListTransfersScenario
