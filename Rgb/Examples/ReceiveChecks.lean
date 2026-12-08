import Rgb.Examples.ProxyTransfer
import Rgb.Examples.Contracts

/-!
# What a receiver accepts

A receiver accepts an assignment of the type its invoice requests, unless the invoice requests
any, with an amount the receive amount policy accepts. A donation is accepted whatever it pays,
as refusing it would not stop it. The checks apply out of band, through a proxy and to each
transfer to a reusable invoice; a policy other than `whatever` needs a non-zero amount. A payment
another transfer received is left out: a repeat payer's history carries its earlier payment, and
a copy of a received transfer is refused when discovered; a refresh rolled back leaves its
transfers on the proxies, as their releases wait for its changes to be saved. A sync drops the
outputs of a transaction replaced before confirming, or marks those a receive refers to as not
existing; a payment to a blinded UTXO gone that way is refused.
-/

namespace Rgb.Examples.ReceiveChecksScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Lib.ProxyCrypto Rgb.Examples.ProxyTransferScenario

/-! ## The type and amount a receiver accepts -/

-- the amount of an assignment, and the amount an invoice requests: zero requests any amount
#guard [Assignment.fungible 100, .fungible 0, .inflationRight 500, .nonFungible, .linkRight,
    .mintRight, .any].map (·.amount?)
  == [some 100, some 0, some 500, none, none, none, none]
#guard [Assignment.fungible 100, .fungible 0, .inflationRight 500, .inflationRight 0, .nonFungible,
    .any].map (·.requestedAmount?)
  == [some 100, none, some 500, none, none, none]
/-- The three policies. -/
def policies : List ReceiveAmountPolicy := [.whatever, .exact, .atLeast]
-- 65, 66 and 67 received for 66 requested, as a fungible amount or an inflation right
#guard ([65, 66, 67].map fun n => [Assignment.fungible, .inflationRight].map fun f =>
    policies.map fun p => Wallet.receivedMatchesRequested (f 66) p (f n))
  == [[[true, false, false], [true, false, false]], [[true, true, true], [true, true, true]],
    [[true, false, true], [true, false, true]]]
-- no requested amount accepts any amount
#guard policies.all fun p => Wallet.receivedMatchesRequested (.fungible 0) p (.fungible 1)
-- another type is refused, whatever the policy and the amount
#guard policies.all fun p =>
  [(Assignment.fungible 66, Assignment.inflationRight 66), (.fungible 66, .nonFungible),
    (.inflationRight 5, .fungible 5), (.nonFungible, .fungible 1)].all fun (r, x) =>
      !Wallet.receivedMatchesRequested r p x
-- the same type without an amount is accepted
#guard Wallet.receivedMatchesRequested .nonFungible .whatever .nonFungible

/-! ## Out of band: an inflation right paying an invoice -/

open Rgb.Examples.ContractsScenario in
/-- Bob's out-of-band blind receive asking for `asked`, paid `paid` of Alice's IFA asset (donated
or not): his wallet and the transfers his handover of the consignment reports. -/
def ifaPaid (asked paid : Assignment) (donation : Bool := false) :
    Result (Wallet × List (Nat × RefreshedTransfer)) := do
  let r := received (bob1.blindReceive wInf none asked (wInf.now + 86400))
  let to : Recipient := { recipientId := r.2.recipientId, assignment := paid }
  let (a, op) ← aliceInf.1.sendBegin wInf aliceO [(ifaId, [to])] donation 1 1 (wInf.now + 3600)
  let e ← a.sendEnd wInf aliceO (a.signed op.psbt)
  let (w, _, out) ← r.1.provideOutOfBandConsignment (handOver e.2.1 (sentOf e)) bobO oobPath
  return (w, out)
/-- The statuses a handover reports. -/
def handover (r : Result (Wallet × List (Nat × RefreshedTransfer))) :
    Result (List (Option TransferStatus)) :=
  r.map fun x => x.2.map (·.2.updatedStatus)

-- an inflation right paying an invoice asking for that amount of the asset is refused
#guard handover (ifaPaid (.fungible 20) (.inflationRight 20)) == .ok [some .failed]
-- an invoice asking for any assignment accepts it
#guard handover (ifaPaid .any (.inflationRight 20)) == .ok [some .waitingBroadcast]
-- so does the first invoice when it is donated: refusing it would not stop it
def donatedRight : Result (Wallet × List (Nat × RefreshedTransfer)) :=
  ifaPaid (.fungible 20) (.inflationRight 20) true
#guard handover donatedRight == .ok [some .waitingConfirmations]
-- the transfer shows what was requested and what was received
#guard (donatedRight.bind fun x => x.1.listTransfers default .anyOrNone).map
    (·.map fun t => (t.requestedAssignment, t.assignments))
  == .ok [(some (.fungible 20), [.inflationRight 20])]

/-! ## Through a proxy: the receive amount policy -/

/-- A receive of Bob through the proxy asking for 66 with policy `p`, blind or witness. -/
def ask66 (w : Wallet) (world : World) (p : ReceiveAmountPolicy) (witness : Bool) :
    Wallet × World × ReceiveData :=
  (w.receive world witness none (.fungible 66) exp [endpoint] (online := some bobO) (policy := p))
    |>.toOption.get!
/-- A proxy recipient paying `n` to a receive, with a witness output when `witness`. -/
def pay (d : ReceiveData) (n : UInt64) (witness : Bool) : Recipient :=
  { toProxy d n with witnessData := if witness then some ⟨1000, none⟩ else none }
/-- The status and policy of each of a wallet's transfers (rows only: no files needed). -/
def policiesOf (w : Wallet) : Result (List (TransferStatus × Option ReceiveAmountPolicy)) :=
  (w.listTransfers default .anyOrNone).map (·.map fun t => (t.status, t.receiveAmountPolicy))
/-- The status and assignments of each of a wallet's transfers (rows only: no files needed). -/
def creditsOf (w : Wallet) : Result (List (TransferStatus × List Assignment)) :=
  (w.listTransfers default .anyOrNone).map (·.map fun t => (t.status, t.assignments))

def exactUnder : Wallet × World × ReceiveData := ask66 bob1 wp .exact false
def exactOver : Wallet × World × ReceiveData := ask66 exactUnder.1 exactUnder.2.1 .exact true
def atLeastUnder : Wallet × World × ReceiveData :=
  ask66 exactOver.1 exactOver.2.1 .atLeast true
def begunU : Wallet × SendBeginResult :=
  (aliceBegin alice5 atLeastUnder.2.1 [pay exactUnder.2.2 65 false, pay exactOver.2.2 67 true,
    pay atLeastUnder.2.2 65 true]).toOption.get!
def endedU : Wallet × World × OperationResult := aliceEnd begunU atLeastUnder.2.1
def bobU : Refreshed := refreshed atLeastUnder.1 endedU.2.1 bobO
-- exact paid less (blind), exact paid more and at least paid less (witness): all refused
#guard outcomes bobU == List.replicate 3 ⟨some .failed, none⟩
-- each failed transfer shows the policy it was checked with
#guard policiesOf bobU.1
  == .ok [(.failed, some .exact), (.failed, some .exact), (.failed, some .atLeast)]
-- the send fails
#guard reported (refreshed endedU.1 bobU.2.1 aliceO) (batchOf endedU.1 begunU.2.txid)
  == some ⟨some .failed, none⟩

def exact : Wallet × World × ReceiveData := ask66 bob1 wp .exact false
def atLeastOver : Wallet × World × ReceiveData := ask66 exact.1 exact.2.1 .atLeast true
def whateverUnder : Wallet × World × ReceiveData :=
  ask66 atLeastOver.1 atLeastOver.2.1 .whatever true
def begunA : Wallet × SendBeginResult :=
  (aliceBegin alice5 whateverUnder.2.1 [pay exact.2.2 66 false, pay atLeastOver.2.2 67 true,
    pay whateverUnder.2.2 65 true]).toOption.get!
def endedA : Wallet × World × OperationResult := aliceEnd begunA whateverUnder.2.1
def bobA : Refreshed := refreshed whateverUnder.1 endedA.2.1 bobO
-- exact paid exactly (blind), at least paid more and whatever paid less (witness): accepted
#guard outcomes bobA == [⟨some .waitingBroadcast, none⟩, ⟨some .waitingBroadcast, none⟩,
  ⟨some .waitingConfirmations, none⟩]
def aliceA : Refreshed := refreshed endedA.1 bobA.2.1 aliceO
#guard reported aliceA (batchOf endedA.1 begunA.2.txid) == some ⟨some .waitingConfirmations, none⟩
def bobADone : Refreshed := refreshed bobA.1 (mined aliceA.2.1) bobO
-- each settles, crediting the amount sent to it
#guard creditsOf bobADone.1
  == .ok [(.settled, [.fungible 66]), (.settled, [.fungible 67]), (.settled, [.fungible 65])]
#guard bobADone.1.assetBalance usdt == .ok ⟨198, 198, 198⟩

def donated : Wallet × World × ReceiveData := ask66 bob1 wp .exact false
def begunDn : Wallet × SendBeginResult :=
  (alice5.sendBegin donated.2.1 aliceO [(usdt, [pay donated.2.2 65 false])] true 1 1 opExp
    (some endpoint)).toOption.get!
def endedDn : Wallet × World × OperationResult := aliceEnd begunDn donated.2.1
def bobDn : Refreshed := refreshed donated.1 endedDn.2.1 bobO
-- a donation paying less than an exact policy asks is accepted, as it is broadcast already
#guard outcomes bobDn == [⟨some .waitingConfirmations, none⟩]
#guard creditsOf (refreshed bobDn.1 (mined bobDn.2.1) bobO).1 == .ok [(.settled, [.fungible 65])]

/-! ## A reusable invoice -/

def rqE : Wallet × World × ReceiveData :=
  (bob1.blindReceive wp none (.fungible 66) exp [endpoint] (online := some bobO) (quota := 3)
    (policy := .exact)).toOption.get!
def e1 : Wallet × World × OperationResult :=
  aliceEnd (aliceBegin alice5 rqE.2.1 [toProxy rqE.2.2 66]).toOption.get! rqE.2.1
def e2 : Wallet × World × OperationResult :=
  aliceEnd (aliceBegin e1.1 e1.2.1 [toProxy rqE.2.2 67]).toOption.get! e1.2.1
def bobE : Refreshed := refreshed rqE.1 e2.2.1 bobO
-- each transfer to it is checked with its policy: 66 accepted, 67 refused
#guard outcomes bobE == [⟨some .waitingConfirmations, none⟩, ⟨some .failed, none⟩]
#guard policiesOf bobE.1 == .ok [(.waitingConfirmations, some .exact), (.failed, some .exact)]
def aliceE : Refreshed := refreshed e2.1 bobE.2.1 aliceO
def e3 : Wallet × World × OperationResult :=
  aliceEnd (aliceBegin aliceE.1 aliceE.2.1 [toProxy rqE.2.2 66]).toOption.get! aliceE.2.1
def bobE3 : Refreshed := refreshed bobE.1 e3.2.1 bobO
-- a third transfer paying 66 again is accepted: the second was refused for its amount
#guard outcomes bobE3 == [⟨none, none⟩, ⟨some .waitingConfirmations, none⟩]
#guard creditsOf (refreshed bobE3.1 (mined (refreshed e3.1 bobE3.2.1 aliceO).2.1) bobO).1
  == .ok [(.settled, [.fungible 66]), (.failed, []), (.settled, [.fungible 66])]

/-! ## A policy needs an amount -/

/-- A blind receive of Bob through the proxy asking for `a` with policy `p`. -/
def blindAsk (a : Assignment) (p : ReceiveAmountPolicy) (quota : Nat := 1)
    (online : Option Online := some bobO) : Result (Wallet × World × ReceiveData) :=
  bob1.blindReceive wp none a exp [endpoint] (online := online) (quota := quota) (policy := p)

-- a blind receive asking for any assignment with an exact policy is refused
#guard (blindAsk .any .exact).map (·.2.2) == .error .noReceiveAmount
-- so is an out-of-band witness receive with no amount and a policy needing one
#guard [(Assignment.any, ReceiveAmountPolicy.exact), (.any, .atLeast), (.fungible 0, .exact)].all
  fun (a, p) => (bob1.witnessReceive world2 none a exp (policy := p)).map (·.2.2)
    == .error .noReceiveAmount
-- the transfer of a receive keeps its policy
#guard ((blindAsk (.fungible 66) .atLeast).bind fun r => policiesOf r.1)
  == .ok [(.waitingCounterparty, some .atLeast)]
-- refused after the quota, before the blind quota and the online checks
#guard (blindAsk .any .exact 0).map (·.2.2) == .error (.invalidQuota "must be at least 1")
#guard (blindAsk .any .exact 6).map (·.2.2) == .error .noReceiveAmount
#guard (blindAsk .any .exact (online := none)).map (·.2.2) == .error .noReceiveAmount

/-! ## A repeat payer and a copy of a received transfer -/

/-- Alice's asset with a single allocation, so a second send spends the change of the first. -/
def oneIssued : Wallet × AssetNIA :=
  (alice5.issueAssetNia world2.now "ONE" "One" 0 [1000]).toOption.get!
def rR : Wallet × World × ReceiveData := bobReceive bob1 wp 66 (quota := 2)
/-- Alice's send of 66 of that asset to the reusable invoice, through the proxy. -/
def payOne (w : Wallet) (world : World) : Wallet × World × OperationResult :=
  let b := (w.sendBegin world aliceO [(oneIssued.2.assetId, [toProxy rR.2.2 66])] false 1 1 opExp
    (some endpoint)).toOption.get!
  aliceEnd b world
/-- Bob then Alice refresh, a block is mined, both refresh again. -/
def settle (bob alice : Wallet) (world : World) : Wallet × Wallet × World :=
  let b1 := refreshed bob world bobO
  let a1 := refreshed alice b1.2.1 aliceO
  let b2 := refreshed b1.1 (mined a1.2.1) bobO
  let a2 := refreshed a1.1 b2.2.1 aliceO
  (b2.1, a2.1, a2.2.1)
def p1 : Wallet × World × OperationResult := payOne oneIssued.1 rR.2.1
def s1 : Wallet × Wallet × World := settle rR.1 p1.1 p1.2.1
def p2 : Wallet × World × OperationResult := payOne s1.2.1 s1.2.2
-- the second send carries the first payment, to the same seal, in its history
#guard ((Beneficiary.parse rR.2.2.recipientId).toOption.map fun (_, b) =>
    (Wallet.findPayments (sentOf p2) b).length) == some 2
def s2 : Wallet × Wallet × World := settle s1.1 p2.1 p2.2.1
-- the received one is left out: both transfers settle, each credited once
#guard creditsOf s2.1 == .ok [(.settled, [.fungible 66]), (.settled, [.fungible 66])] &&
  s2.1.assetBalance oneIssued.2.assetId == .ok ⟨132, 132, 132⟩

/-- `w` with Trudy's copy of Alice's first transfer to the reusable invoice `rq`. -/
def copiedTo (w : World) : World :=
  let key := (deriveShared trudy rq.2.2.publicKey).symKey
  let p := Proxy.ConsignmentPost.make trudy iidQ endpoint (Payload.consignment copyQ).hash false
    (Blob.encrypt (.consignment copyQ) key) w.now
  withServer w ((proxyOf w).consignmentPost p).toOption.get!
/-- Bob after receiving Alice's first transfer, then the world with Trudy's copy. -/
def bobQ1 : Refreshed := refreshed rq.1 q1e.2.1 bobO
def lateCopy : World := copiedTo bobQ1.2.1
-- the copy takes the invoice's other slot
#guard (proxyOf lateCopy).invoiceCheck [iidQ] == [(iidQ, .full)]
def bobLate : Refreshed := refreshed bobQ1.1 lateCopy bobO
-- discovery refuses it, as its payment is received: no transfer, deleted on the proxy, the slot
-- free again
#guard (bobLate.1.db.transfers.filter (·.invoiceIdx.isSome)).length == 1 &&
  ((proxyOf bobLate.2.1).transferList iidQ).map (·.length) == .ok 1 &&
  (proxyOf bobLate.2.1).invoiceCheck [iidQ] == [(iidQ, .available)]

/-! ## A refresh rolled back -/

/-- Alice's second transfer to the reusable invoice `rq`, once Bob received her first. -/
def q2Late : Wallet × SendBeginResult :=
  (aliceBegin q1e.1 bobQ1.2.1 [toProxy rq.2.2 100]).toOption.get!
def q2LateE : Wallet × World × OperationResult := aliceEnd q2Late bobQ1.2.1
/-- Bob's refresh discovering it, its changes never saved: its result and the world after it. -/
def rolled : Result (Wallet × List (Nat × RefreshedTransfer)) × World :=
  (bobQ1.1.refreshStep none []).exec q2LateE.2.1
-- it added the transfer and accepted it
#guard (rolled.1.map fun x => (x.1.db.batchByTxid? q2Late.2.txid true).map (·.status))
  == .ok (some .waitingConfirmations)
-- the transfer stays pending on the proxy: its release waits for the changes to be saved
#guard ((proxyOf rolled.2).transferList iidQ).map (·.map (·.2)) == .ok [.retrieved, .pending]
def bobAfterRollback : Refreshed := refreshed bobQ1.1 rolled.2 bobO
-- Bob's next refresh discovers it again, accepts it, then releases it
#guard outcomes bobAfterRollback == [⟨none, none⟩, ⟨some .waitingConfirmations, none⟩] &&
  (bobAfterRollback.1.db.transfers.filter (·.invoiceIdx.isSome)).length == 2 &&
  ((proxyOf bobAfterRollback.2.1).transferList iidQ).map (·.map (·.2))
    == .ok [.retrieved, .retrieved]

/-! ## Receives replaced before confirming -/

def dave0 : Wallet := (Wallet.create dataOf (keysOf "dave")).toOption.get!
def daveAddr : Script × Wallet := dave0.newColoredAddress
/-- A payer's unconfirmed transaction paying 5000 sats to `s`, its version `n`. -/
def payerTx (s : Script) (n : Nat) : Tx :=
  { inputs := [], outputs := [⟨5000, s⟩], lockTime := (7000 + n).toUInt32 }
/-- The only colored UTXO Dave gets, from the payer. -/
def daveUtxo : Outpoint := (payerTx daveAddr.1 0).outpoint 0
def wPaid : World :=
  { wp with chain := { wp.chain with mempool := wp.chain.mempool ++ [payerTx daveAddr.1 0] } }
/-- `w` with the payer's transaction replaced by one paying `s`. -/
def replacedTo (w : World) (s : Script) : World :=
  let c := w.chain.evict (payerTx daveAddr.1 0).txid
  { w with chain := { c with mempool := c.mempool ++ [payerTx s 1] } }
def daveOn : Wallet × Online × Result Unit := daveAddr.2.goOnline wPaid
def daveO : Online := daveOn.2.1
/-- The UTXOs a wallet lists. -/
def utxosOf (w : Wallet) : List Utxo := w.listUnspents.map (·.utxo)
-- Dave sees the payer's unconfirmed transaction
#guard daveOn.2.2 == .ok () && utxosOf daveOn.1 == [⟨daveUtxo, 5000, true, true, some 0⟩]
/-- The payer's transaction replaced by one paying elsewhere, and by one paying Dave again. -/
def wElse : World := replacedTo wPaid (bob1.coloredScript 0)
def wSame : World := replacedTo wPaid daveAddr.1
-- a sync drops the output of the replaced transaction, and registers the replacement's
#guard (daveOn.1.sync wElse daveO ⟨.colored, .fastSync⟩).map (utxosOf ·) == .ok []
#guard (daveOn.1.sync wSame daveO ⟨.colored, .fastSync⟩).map (utxosOf ·)
  == .ok [⟨(payerTx daveAddr.1 1).outpoint 0, 5000, true, true, some 0⟩]
-- going online again passes the consistency check
#guard (daveOn.1.goOnline wElse).2.2 == .ok () && (daveOn.1.goOnline wSame).2.2 == .ok ()

def daveB : Wallet × World × ReceiveData :=
  (daveOn.1.blindReceive wPaid none (.fungible 66) exp [endpoint] (online := some daveO))
    |>.toOption.get!
def wBR : World := replacedTo daveB.2.1 (bob1.coloredScript 0)
def daveBS : Wallet := (daveB.1.sync wBR daveO ⟨.colored, .fastSync⟩).toOption.get!
-- the UTXO Dave blinded is dropped once the payer replaces its transaction
#guard utxosOf daveBS == []
def begunBR : Wallet × SendBeginResult :=
  (aliceBegin alice5 wBR [toProxy daveB.2.2 66]).toOption.get!
def sentB : Wallet × World × OperationResult := aliceEnd begunBR wBR
def daveBR : Refreshed := refreshed daveBS sentB.2.1 daveO
-- a payment to it is refused before its asset is registered; the send fails
#guard outcomes daveBR == [⟨some .failed, none⟩] &&
  daveBR.1.listAssets ==
    { nia := some [], uda := some [], cfa := some [], ifa := some [], bfa := some [] }
#guard reported (refreshed sentB.1 daveBR.2.1 aliceO) (batchOf sentB.1 begunBR.2.txid)
  == some ⟨some .failed, none⟩

def daveQ : Wallet × World × ReceiveData :=
  (daveOn.1.blindReceive wPaid none (.fungible 66) exp [endpoint] (online := some daveO)
    (quota := 2)).toOption.get!
def dq1 : Wallet × World × OperationResult :=
  aliceEnd (aliceBegin alice5 daveQ.2.1 [toProxy daveQ.2.2 66]).toOption.get! daveQ.2.1
def daveQ1 : Refreshed := refreshed daveQ.1 dq1.2.1 daveO
def aliceQ1 : Refreshed := refreshed dq1.1 daveQ1.2.1 aliceO
-- a reusable invoice on that UTXO accepts a first payment
#guard outcomes daveQ1 == [⟨some .waitingConfirmations, none⟩] &&
  outcomes aliceQ1 == [⟨some .waitingConfirmations, none⟩]
def wQR : World := replacedTo aliceQ1.2.1 (bob1.coloredScript 0)
def daveQS : Wallet := (daveQ1.1.sync wQR daveO ⟨.colored, .fastSync⟩).toOption.get!
-- once replaced, the UTXO the payment refers to stays, not existing
#guard utxosOf daveQS == [⟨daveUtxo, 5000, true, false, some 0⟩]
def dq2b : Wallet × SendBeginResult :=
  (aliceBegin aliceQ1.1 wQR [toProxy daveQ.2.2 66]).toOption.get!
def dq2 : Wallet × World × OperationResult := aliceEnd dq2b wQR
def daveQ2 : Refreshed := refreshed daveQS dq2.2.1 daveO
-- the second payment is refused, and its send fails
#guard outcomes daveQ2 == [⟨none, none⟩, ⟨some .failed, none⟩] &&
  reported (refreshed dq2.1 daveQ2.2.1 aliceO) (batchOf dq2.1 dq2b.2.txid)
    == some ⟨some .failed, none⟩

/-- Bob after syncing the witness receive's transaction, broadcast once his ACK released it. -/
def wTxid : Txid := begunW.2.txid
def bobWS : Wallet := (bobW.1.sync bobW.2.1 bobO ⟨.colored, .fastSync⟩).toOption.get!
/-- The UTXOs of that transaction Bob lists. -/
def wUtxos (w : Wallet) : List Utxo := (utxosOf w).filter (·.outpoint.txid == wTxid)
#guard (wUtxos bobWS).map (·.exists_) == [true]
-- the sender replaces it with a mined transaction not paying Bob: the output stays, not
-- existing, and Bob goes online again
def wWGone : World := mined { bobW.2.1 with chain := bobW.2.1.chain.evict wTxid }
#guard ((bobWS.sync wWGone bobO ⟨.colored, .fastSync⟩).map fun w => (wUtxos w).map (·.exists_))
  == .ok [false]
#guard (bobWS.goOnline wWGone).2.2 == .ok ()
-- a transaction no longer reported, then reported again later, exists again: a fast sync
-- watches the scripts of a dropped transaction
def wNotRep : World := { bobW.2.1 with chain := bobW.2.1.chain.evict wTxid }
def bobNotRep : Wallet := (bobWS.sync wNotRep bobO ⟨.colored, .fastSync⟩).toOption.get!
def wRepAgain : World := bobW.2.1.setTime (bobW.2.1.now + 1)
#guard (wUtxos bobNotRep).map (·.exists_) == [false] &&
  ((bobNotRep.sync wRepAgain bobO ⟨.colored, .fastSync⟩).map fun w => (wUtxos w).map (·.exists_))
    == .ok [true]
-- reported again at the time it was evicted, BDK still holds it as evicted
#guard ((bobNotRep.sync bobW.2.1 bobO ⟨.colored, .fastSync⟩).map fun w =>
  (wUtxos w).map (·.exists_)) == .ok [false]

/-- Bob's UTXO creation, which the chain no longer holds. -/
def createdTxid : Txid := (bob1.db.walletTransactions.headD default).txid
def wNotReported : World := { bobCreated.2.1 with chain := bobCreated.2.1.chain.evict createdTxid }
-- the wallet's own transaction stays: its UTXOs, the vanilla change too, are still listed, and
-- Bob goes online
#guard (bob1.sync wNotReported bobO ⟨.colored, .fastSync⟩).map (fun w =>
    ((utxosOf w).filter (·.outpoint.txid == createdTxid)).map (·.exists_))
  == .ok [true, true, true, true, true, true] &&
  (bob1.goOnline wNotReported).2.2 == .ok ()

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.ReceiveChecksScenario
