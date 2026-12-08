import Rgb.Examples.Mint

/-!
# Reject lists in wallet operations

Alice issues an IFA asset of 30 and 100 with an inflation right of 50, its reject list at
`rlUrl`. A burn, an inflation and a send leave out the inputs the list rejects and select inputs
again for what they need and the rejected state, failing when the rest does not cover it; each
attempt takes a change address of its own. The consignment of a burn passes the standalone
validation until the list rejects its history. rgb-lib's burn, inflation and link scenarios run
on assets of their own. Bob refuses a transfer paying him state whose history the list rejects,
unless an allowed opout shields it; through a proxy he NACKs it and Alice's send fails. A list he
cannot read fails his refresh of the transfer, which waits. Once he holds a transfer, his sends
follow the list on its history. Then a BFA mint: a receiver checking a mint refuses it when the
list rejects what it pays, but a mint whose lock may have been made is accepted whatever the
list says; a minter leaves rejected mint rights out; a list on a chain without an RPC URL.
-/

namespace Rgb.Examples.RejectListWalletScenario

open Rgb Rgb.Lib Rgb.Lib.Evm Rgb.Lib.ProxyCrypto Rgb.Examples.WalletScenario
  Rgb.Examples.TransferScenario Rgb.Examples.ProxyTransferScenario Rgb.Examples.MintScenario

def rlUrl : String := "https://rl.test/rj"
def rlUtxos : Wallet × World × Nat := (alice5.createUtxos world2 aliceO false).toOption.get!
def rlW0 : World := { rlUtxos.2.1 with chain := rlUtxos.2.1.chain.mine }
def rlIssued : Wallet × AssetIFA :=
  (rlUtxos.1.issueAssetIfa rlW0.now "RJ" "Rejectable" 0 [30, 100] [50]
    (rejectListUrl := some rlUrl)).toOption.get!
def rj : String := rlIssued.2.assetId
def aliceRl : Wallet := rlIssued.1
/-- The opout holding a state in a wallet's stash. -/
def opoutOf (w : Wallet) (st : AllocatedState) : Opout :=
  ((w.stock.allocs.find? (·.state == st)).map (·.opout)).getD default
def o30 : Opout := opoutOf aliceRl (.amount 30)
def o100 : Opout := opoutOf aliceRl (.amount 100)
def o50 : Opout := opoutOf aliceRl (.amount 50)
/-- The world with the list serving `body`. -/
def wr (body : String) : World := rlW0.withRejectList rlUrl body
def spentOf {α : Type} [BeginOf α] (r : Result (Wallet × α)) :
    Result (List (String × Outpoint × Assignment)) :=
  r.map (begunOp · |>.spent)
def fungible (n : Nat) : AssignmentsCollection := { fungible := n }
/-- What an operation spends, moves along and keeps as change. -/
def moves {α : Type} [BeginOf α] (r : Result (Wallet × α)) :
    Result (List Assignment × List Assignment × List Assignment) :=
  r.map fun b => let op := begunOp b
    (op.spent.map (·.2.2), op.extra.map (·.2.2.1), op.changes.map (·.2.1))

/-! ## Burn and inflate -/

-- with nothing rejected a burn of 20 spends the 30, the smallest
#guard (spentOf (aliceRl.burnBegin (wr "") aliceO rj 20)).map (·.map (·.2.2))
  == .ok [.fungible 30]
def burn20 : Result (Wallet × BurnBeginResult) :=
  aliceRl.burnBegin (wr (toString o30)) aliceO rj 20
-- the 30 rejected, the selection runs again for 50: the burn spends the 100, the 30 moves along
#guard moves burn20 == .ok ([.fungible 100], [.fungible 30], [.fungible 80])
-- a burn the rest covers only with the 30 fails, with what the selection found for 131
#guard spentOf (aliceRl.burnBegin (wr (toString o30)) aliceO rj 101)
  == .error (.insufficientAssignments rj (fungible 130))
-- the latest decision wins: allowed again, the 30 is spent
#guard (spentOf (aliceRl.burnBegin (wr s!"{o30}\n!{o30}") aliceO rj 20)).map (·.map (·.2.2))
  == .ok [.fungible 30]
-- an inflation spends the only inflation right, unless rejected
#guard (spentOf (aliceRl.inflateBegin (wr "") aliceO rj [10])).map (·.map (·.2.2))
  == .ok [.inflationRight 50]
#guard spentOf (aliceRl.inflateBegin (wr (toString o50)) aliceO rj [10])
  == .error (.insufficientAssignments rj { inflation := 50 })
-- a list that cannot be read stops the operation
#guard spentOf (aliceRl.burnBegin rlW0 aliceO rj 20)
  == .error (.rejectListService s!"error sending request for url ({rlUrl})")
#guard spentOf (aliceRl.burnBegin (wr "" |>.withRejectList rlUrl "" 404) aliceO rj 20)
  == .error (.rejectListService "reject list request failed: HTTP 404 Not Found")
-- so does a list whose HTTP client cannot be built
#guard spentOf (aliceRl.burnBegin { wr "" with clientBuildError := some "builder error" } aliceO
    rj 20) == .error (.restClientBuild "builder error")
-- each attempt builds its transaction with a new change address
#guard (aliceRl.burnBegin (wr "") aliceO rj 20).map (·.1.coloredNext)
    == .ok (aliceRl.coloredNext + 1) &&
  burn20.map (·.1.coloredNext) == .ok (aliceRl.coloredNext + 2)

/-! ## rgb-lib's burn and inflation amounts -/

def rkUrl : String := "https://rl.test/rk"
/-- An asset of 60 and 40 with inflation rights of 60 and 40, its list at `rkUrl`. -/
def rkIssued : Wallet × AssetIFA :=
  (rlUtxos.1.issueAssetIfa rlW0.now "RK" "Kept" 0 [60, 40] [60, 40]
    (rejectListUrl := some rkUrl)).toOption.get!
def rk : String := rkIssued.2.assetId
def aliceRk : Wallet := rkIssued.1
/-- The opout holding an amount of assignment type `ty` in a wallet's stash. -/
def amountOpout (w : Wallet) (ty : AssignmentType) (n : UInt64) : Opout :=
  ((w.stock.allocs.find? fun a => a.opout.ty == ty && a.state == .amount n).map (·.opout)).getD
    default
/-- The world with both 60s rejected. -/
def wk : World := rlW0.withRejectList rkUrl
  s!"{amountOpout aliceRk Schemas.osAsset 60}\n{amountOpout aliceRk Schemas.osInflation 60}"

-- a burn or an inflation only the rejected 60s could cover fails
#guard spentOf (aliceRk.burnBegin wk aliceO rk 41)
  == .error (.insufficientAssignments rk (fungible 100))
#guard spentOf (aliceRk.inflateBegin wk aliceO rk [41])
  == .error (.insufficientAssignments rk { inflation := 100 })
-- one the 40s cover spends them, leaving the 60s out
#guard moves (aliceRk.burnBegin wk aliceO rk 30) == .ok ([.fungible 40], [], [.fungible 10])
#guard moves (aliceRk.inflateBegin wk aliceO rk [30])
  == .ok ([.inflationRight 40], [], [.inflationRight 10])

/-! ## Validating a burn's consignment -/

/-- A burn of `n` by Alice, the list serving `body`, then mined: the world and the consignment
the burn keeps. -/
def burnMined (n : Nat) (body : String) : World × Consignment :=
  let r := (aliceRl.burn (wr body) aliceO rj n).toOption.get!
  let kept := (r.2.1.filesOf r.1.fingerprint).sentConsignments r.2.2.txid
  (mined r.2.1, (kept.headD default).2)
/-- The 30 burned in full. -/
def burnFull : World × Consignment := burnMined 30 ""
/-- 20 burned out of the 100, the 30 rejected at the time: a split of the 100, then the burn. -/
def burnPart : World × Consignment := burnMined 20 (toString o30)
/-- The inputs of the burn transition of a consignment. -/
def burnInputs (c : Consignment) : List Opout :=
  ((c.bundles.flatMap (·.bundle.knownTransitions)).filter
    (·.transition.transitionType == Schemas.tsBurn)).flatMap (·.transition.inputs.toList)
def burnedPart : Opout := (burnInputs burnPart.2).headD default
/-- The standalone validation of a burn's consignment, the list serving `body`. -/
def validateBurn (b : World × Consignment) (body : String) : Result Unit :=
  (NoWallet.validateConsignmentWithResolver "burn.rgb" (.transfer b.2)
    (b.1.chain.resolver .bitcoinRegtest) none
    (some (NoWallet.remoteRejectListResolver (b.1.withRejectList rlUrl body).rejectListWeb
      b.1.evmNet [] false)) none { bitcoinNetwork := .regtest }).map fun _ => ()

-- the full burn spends the 30; the other one burns an output of a split of the 100
#guard burnInputs burnFull.2 == [o30] && (burnInputs burnPart.2).map (·.op != o100.op) == [true]
-- with nothing rejected both validate
#guard validateBurn burnFull "" == .ok () && validateBurn burnPart "" == .ok ()
-- the 30 rejected after its burn refuses it; the other burn moved the 30 along, which its
-- consignment does not carry
#guard validateBurn burnFull (toString o30) == .error (.consignmentRejected [toString o30]) &&
  validateBurn burnPart (toString o30) == .ok ()
-- the 100 rejected taints the burned part of its split, not the change beside it
#guard validateBurn burnPart (toString o100) == .error (.consignmentRejected [toString burnedPart])
  && validateBurn burnFull (toString o100) == .ok ()

/-! ## Link -/

def lkUrl : String := "https://rl.test/lk"
/-- An asset with a link right, its list at `lkUrl`, and a contract issued linked from it. -/
def lkIssued : Wallet × AssetIFA :=
  (rlUtxos.1.issueAssetIfa rlW0.now "LK" "Linkable" 0 [10] [] (rejectListUrl := some lkUrl)
    (linkRight := true)).toOption.get!
def lk : String := lkIssued.2.assetId
def ltIssued : Wallet × AssetIFA :=
  (lkIssued.1.issueAssetIfa rlW0.now "LT" "Linked" 0 [5] [] (linkedFrom := some lk)).toOption.get!
def oLink : Opout :=
  ((ltIssued.1.stock.allocs.find? (·.opout.ty == Schemas.osLink)).map (·.opout)).getD default
/-- Alice links `lk` to the other contract with the list serving `body`. -/
def linkWith (body : String) : Result (Wallet × World × OperationResult) :=
  ltIssued.1.link (rlW0.withRejectList lkUrl body) aliceO lk ltIssued.2.assetId

-- the link right rejected: selected again, it is left out and nothing covers it
#guard (linkWith (toString oLink)).map (·.2.2) == .error (.insufficientAssignments lk {})
-- allowed by a later entry, it is spent and the asset records its link
#guard (linkWith s!"{oLink}\n!{oLink}").map (fun r => (r.1.db.asset? lk).bind (·.linkedToContract))
  == .ok (some ltIssued.2.assetId)

/-! ## Send -/

def bobRl : Wallet × ReceiveData :=
  received (bob1.blindReceive rlW0 none (.fungible 20) (rlW0.now + 86400))
def toBobRl (n : UInt64) : Recipient :=
  { recipientId := bobRl.2.recipientId, assignment := .fungible n }
def sendWith (body : String) (n : UInt64) : Result (Wallet × SendBeginResult) :=
  aliceRl.sendBegin (wr body) aliceO [(rj, [toBobRl n])] false 1 1 (rlW0.now + 3600)

-- the 30 rejected, a send of 20 spends the 100
#guard (spentOf (sendWith (toString o30) 20)).map (·.map (·.2.2)) == .ok [.fungible 100]
-- one of 101 fails
#guard spentOf (sendWith (toString o30) 101) == .error (.insufficientAssignments rj (fungible 130))
#guard spentOf (aliceRl.sendBegin rlW0 aliceO [(rj, [toBobRl 20])] false 1 1 (rlW0.now + 3600))
  == .error (.rejectListService s!"error sending request for url ({rlUrl})")

/-! ## Receive -/

def rlBegun : Wallet × SendBeginResult := (sendWith (toString o30) 20).toOption.get!
def rlEnded : Wallet × World × OperationResult :=
  (rlBegun.1.sendEnd (wr (toString o30)) aliceO (rlBegun.1.signed rlBegun.2.psbt)).toOption.get!
def rlCons : Consignment := (sentOf rlEnded)
/-- The opout paying Bob: the second output of the transition spending the 100, as Alice's
change, a revealed seal, sorts before his concealed one. -/
def paid : Opout := ((rlCons.bundles.flatMap (·.bundle.knownTransitions)).find?
  (·.transition.inputs.toList.contains o100)).map (⟨·.opid, Schemas.osAsset, 1⟩)
  |>.getD default
/-- Bob's out-of-band receive with the list serving `body`: the status of his receive. -/
def bobGets (body : String) : Result (List (Option TransferStatus)) :=
  (bobRl.1.provideOutOfBandConsignment (handOver (rlEnded.2.1.withRejectList rlUrl body) rlCons)
    bobO oobPath).map
    fun r => r.2.2.map (·.2.updatedStatus)

-- nothing rejected: accepted, waiting for the broadcast
#guard bobGets "" == .ok [some .waitingBroadcast]
-- the 30 moved to change is not in the history the consignment proves
#guard bobGets (toString o30) == .ok [some .waitingBroadcast]
-- the opout paying him rejected: refused
#guard bobGets (toString paid) == .ok [some .failed]
-- an ancestor rejected taints it
#guard bobGets (toString o100) == .ok [some .failed]
-- unless allowed again, or shielded by an allowed opout below it
#guard bobGets s!"{o100}\n!{o100}" == .ok [some .waitingBroadcast]
#guard bobGets s!"{o100}\n!{paid}" == .ok [some .waitingBroadcast]
-- a list that cannot be read is an error: the receive stays waiting
#guard (bobRl.1.provideOutOfBandConsignment
    (handOver { rlEnded.2.1 with rejectListServers := [] } rlCons) bobO oobPath).map (fun _ => ())
  == .error (.rejectListService s!"error sending request for url ({rlUrl})")
/-- The operations DAG of Bob's consignment, as phase 1 builds it for a receive. -/
def rlDag : Option (List Rgb.DagNode) :=
  (rlCons.validateDeterministic true AssetSchema.ifa.rules
    { chainNet := bob1.chainNet, buildOpsDag := true }).toOption.bind (·.opsDag)
-- the refusal names the rejected opouts
#guard bobRl.1.checkReceivedRejectList (wr (toString o100)) .ifa rlCons rlDag [paid]
  == .error (.consignmentRejected [toString paid])
#guard bobRl.1.checkReceivedRejectList (wr (toString o100)) .ifa rlCons none [paid]
  == .error (.internal "no operations DAG to check against the reject list")
-- the list is read before the DAG is looked for
#guard bobRl.1.checkReceivedRejectList rlW0 .ifa rlCons none [paid]
  == .error (.rejectListService s!"error sending request for url ({rlUrl})")
-- an opout the list decides on is not looked for in the DAG; any other one is
#guard NoWallet.rejectedOrigins [] { reject := [paid] } [paid] == .ok [paid] &&
  NoWallet.rejectedOrigins [] { allow := [paid] } [paid] == .ok []
#guard NoWallet.rejectedOrigins [] {} [paid] == .error (.internal "opout not found in DAG")

/-! ## Through a proxy -/

/-- Bob's invoice for 20 on the proxy at `url`, the list serving nothing. -/
def rpRl : Wallet × World × ReceiveData :=
  bobReceive bob1 ((wr "").withProxy (Proxy.Server.init url rlW0.now)) 20
def rpIdx : Nat := rpRl.2.2.batchTransferIdx
def begunRp : Wallet × SendBeginResult :=
  (aliceRl.sendBegin rpRl.2.1 aliceO [(rj, [toProxy rpRl.2.2 20])] false 1 1 opExp
    (some endpoint)).toOption.get!
def endedRp : Wallet × World × OperationResult :=
  (begunRp.1.sendEnd rpRl.2.1 aliceO (begunRp.1.signed begunRp.2.psbt)).toOption.get!
def sendRpIdx : Nat := batchOf endedRp.1 begunRp.2.txid
/-- The opout paying Bob, of the transition spending the 30, and Alice's change beside it,
which sorts first by its revealed seal. -/
def paidP : Opout :=
  (((sentOf endedRp).bundles.flatMap (·.bundle.knownTransitions)).find?
    (·.transition.inputs.toList.contains o30)).map (⟨·.opid, Schemas.osAsset, 1⟩)
    |>.getD default
def changeP : Opout := { paidP with no := 0 }
/-- Bob's refresh with the list serving `body`. -/
def bobP (body : String) : Refreshed :=
  refreshed rpRl.1 (endedRp.2.1.withRejectList rlUrl body) bobO
def tidRp : String := transferId (invoiceId rpRl.2.2.recipientId rpRl.2.2.publicKey)
  (SecretKey.pk ⟨(opOf begunRp.1 begunRp.2.txid).operationSecretKey.getD ""⟩)
def nackedRp : Refreshed := bobP (toString paidP)

-- with nothing rejected the send spends the 30
#guard (opOf begunRp.1 begunRp.2.txid).spent.map (·.2.2) == [.fungible 30]
-- what pays Bob rejected: he refuses it, NACKing it on the proxy
#guard reported nackedRp rpIdx == some ⟨some .failed, none⟩ &&
  ((proxyOf nackedRp.2.1).ackGet [tidRp]).map (·.acks) == .ok [(tidRp, false)]
-- Alice reads the NACK: her send fails
#guard reported (refreshed endedRp.1 nackedRp.2.1 aliceO) sendRpIdx == some ⟨some .failed, none⟩
/-- The world where the list cannot be read. -/
def noList : World := { endedRp.2.1 with rejectListServers := [] }
/-- The error of a read of the list at `rlUrl` while it is not served. -/
def unserved : Error := .rejectListService s!"error sending request for url ({rlUrl})"
-- a list Bob cannot read fails his refresh of the transfer, which waits
#guard reported (refreshed rpRl.1 noList bobO) rpIdx == some ⟨none, some unserved⟩
-- failing it before it expires refreshes it first: the error stands
#guard (rpRl.1.failTransfers noList bobO (some rpIdx)).2.2 == .error unserved

def bobAcc : Refreshed := bobP ""
def aliceAcc : Refreshed := refreshed endedRp.1 bobAcc.2.1 aliceO
def bobSet : Refreshed := refreshed bobAcc.1 (mined aliceAcc.2.1) bobO
def aliceSet : Refreshed := refreshed aliceAcc.1 bobSet.2.1 aliceO
-- with nothing rejected he accepts it, and both settle once it is mined
#guard reported bobAcc rpIdx == some ⟨some .waitingConfirmations, none⟩ &&
  reported bobSet rpIdx == some ⟨some .settled, none⟩ &&
  reported aliceSet sendRpIdx == some ⟨some .settled, none⟩
/-- An invoice of Alice for Bob to pay. -/
def aliceInv : Wallet × ReceiveData :=
  received (aliceSet.1.blindReceive aliceSet.2.1 none (.fungible 20) (aliceSet.2.1.now + 86400))
/-- Bob's send of his 20 to Alice, the list serving `body`. -/
def bobSends (body : String) : Result (Wallet × SendBeginResult) :=
  bobSet.1.sendBegin (aliceSet.2.1.withRejectList rlUrl body) bobO
    [(rj, [{ recipientId := aliceInv.2.recipientId, assignment := .fungible 20 }])] false 1 1
    (aliceSet.2.1.now + 3600)

-- his 20 rejected, or the 30 in its history: he cannot send it
#guard spentOf (bobSends (toString paidP)) == .error (.insufficientAssignments rj (fungible 20))
#guard spentOf (bobSends (toString o30)) == .error (.insufficientAssignments rj (fungible 20))
-- allowed again, allowed below the rejected 30, or with only Alice's change beside it rejected:
-- he sends it
#guard [s!"{paidP}\n!{paidP}", s!"{o30}\n!{paidP}", toString changeP].all fun b =>
  (spentOf (bobSends b)).map (·.map (·.2.2)) == .ok [.fungible 20]

/-! ## A BFA mint and the list on its chain -/

def rlHex : String := "0x" ++ rep 'c' 40
def rlAddress : EvmAddress := ⟨List.replicate 20 0xcc⟩
/-- Chain 1 with the bridge and the reject list contract holding `es`. -/
def ledgerRl (latest fin : Nat) (es : List RejectListRecord) (locks : List LockRecord := [])
    (supply : Nat := 0) : EvmLedger :=
  { chainId := 1, latest, finalized := fin
    accounts := [{ address := bridgeAddress, code := .bridge locks supply },
                 { address := rlAddress, code := .rejectList es }] }
def wRl0 : World := withLedger wp (ledgerRl 50 45 [])
def bfaRl : Wallet × AssetBFA :=
  (alice5.issueAssetBfa wRl0.now "₿RJ" "Rejectable" 0 3 1 bridgeHex
    (rejectListAddress := some rlHex)).toOption.get!
def onRl : Wallet × Online × Result Unit := bfaRl.1.goOnline wRl0 (evmChains := chains)
def rcvRl : Wallet × World × ReceiveData := bobInvoice bobM wRl0 500
def mRl : Wallet × World × MintBeginResult :=
  (onRl.1.mintBegin rcvRl.2.1 onRl.2.1 bfaRl.2.assetId (toMint rcvRl.2.2 500) 80 1 1 endpoint)
    |>.toOption.get!
/-- The output of the mint paying Bob. -/
def minted : Opout := ⟨mRl.2.2.details.opid, Schemas.osAsset, 0⟩
def lockRl : LockId := LockId.of mRl.2.2.details.opid mRl.2.2.txid
def rejectMinted : List RejectListRecord := [⟨minted, true, 46⟩]
def bobIdx : Nat := rcvRl.2.2.batchTransferIdx

-- the mint begins: its mint right is not rejected
#guard (opOf mRl.1 mRl.2.2.txid).spent.map (·.2.2) == [.mintRight]
-- checking a mint whose lock is not recorded, Bob refuses one the list rejects
def bobRefuses : Refreshed :=
  refreshed rcvRl.1 (withLedger mRl.2.1 (ledgerRl 50 45 rejectMinted)) bobMO
#guard reported bobRefuses bobIdx == some ⟨some .failed, none⟩
-- with no contract at the list's address on his chain he cannot read the list: his refresh
-- fails and the mint waits, unchecked
def bobNoCode : Refreshed := refreshed rcvRl.1 (withLedger mRl.2.1 (ledgerAt 50 45)) bobMO
def noCode : Error := .network s!"no contract at the reject list address {rlHex}"
#guard reported bobNoCode bobIdx == some ⟨none, some noCode⟩ &&
  (bobNoCode.1.getReceivedMint bobNoCode.2.1 rcvRl.2.2.recipientId).isEmpty
-- a mint he checked before the list rejected it completes: its lock may have been made
def bobChecks : Refreshed := refreshed rcvRl.1 (withLedger mRl.2.1 (ledgerRl 50 45 [])) bobMO
#guard reported bobChecks bobIdx == some ⟨none, none⟩ &&
  (bobChecks.1.getReceivedMint bobChecks.2.1 rcvRl.2.2.recipientId).length == 1
def bobAccepts : Refreshed := refreshed bobChecks.1
  (withLedger bobChecks.2.1 (ledgerRl 60 55 rejectMinted [⟨lockRl, 500, 52⟩] 500)) bobMO
#guard reported bobAccepts bobIdx == some ⟨some .waitingBroadcast, none⟩
-- so does one whose lock is recorded when he checks it
def bobRecorded : Refreshed := refreshed rcvRl.1
  (withLedger mRl.2.1 (ledgerRl 55 50 rejectMinted [⟨lockRl, 500, 52⟩] 500)) bobMO
#guard reported bobRecorded bobIdx == some ⟨none, none⟩ &&
  (bobRecorded.1.getReceivedMint bobRecorded.2.1 rcvRl.2.2.recipientId).length == 1

-- so does one he sees first once its lock is finalized
#guard reported (refreshed rcvRl.1
    (withLedger mRl.2.1 (ledgerRl 60 55 rejectMinted [⟨lockRl, 500, 52⟩] 500)) bobMO) bobIdx
  == some ⟨some .waitingBroadcast, none⟩

/-- Alice's mint rights, in the order a selection meets them. -/
def rightsRl : List Opout :=
  (onRl.1.stock.allocs.filter (·.opout.ty == Schemas.osMint)).map (·.opout)
/-- Alice's mint to Bob with the list contract holding `es`, finalized at block 45. -/
def mintWith (es : List RejectListRecord) : Result (Wallet × World × MintBeginResult) :=
  onRl.1.mintBegin (withLedger rcvRl.2.1 (ledgerRl 50 45 es)) onRl.2.1 bfaRl.2.assetId
    (toMint rcvRl.2.2 500) 80 1 1 endpoint
/-- Alice's mint to Bob with the list contract rejecting `os`, not finalized yet. -/
def mintRejecting (os : List Opout) : Result (Wallet × World × MintBeginResult) :=
  mintWith (os.map (⟨·, true, 46⟩))
/-- The outputs of the mint rights a mint spends. -/
def mintSpends (es : List RejectListRecord) : Result (List UInt32) :=
  (mintWith es).map fun r => (opOf r.1 r.2.2.txid).spent.map (·.2.1.vout)
def right1 : Opout := rightsRl.headD default

-- with every mint right rejected Alice cannot mint
#guard (mintRejecting rightsRl).map (·.2.2.details.opid)
  == .error (.insufficientAssignments bfaRl.2.assetId { mint := 3 })
-- the first two rejected, the mint spends the third and moves them, each to a UTXO of its own:
-- the bitcoin change and a UTXO holding no mint right
#guard (mintRejecting (rightsRl.take 2)).map (fun r =>
    ((opOf r.1 r.2.2.txid).spent.map (·.2.1.vout),
     (opOf r.1 r.2.2.txid).extra.map fun e => (e.2.1.vout, e.2.2.2.map (·.vout))))
  == .ok ([4], [(2, none), (3, some 0)])
-- on the list contract an allow after a reject counts once finalized, a reject at once
#guard mintSpends [⟨right1, true, 40⟩, ⟨right1, false, 46⟩] == .ok [3] &&
  mintSpends [⟨right1, true, 40⟩, ⟨right1, false, 44⟩] == .ok [2] &&
  mintSpends [⟨right1, true, 40⟩, ⟨right1, false, 42⟩, ⟨right1, true, 47⟩] == .ok [3]

-- the list on a chain Alice has no RPC URL for: her send of a mint right fails
#guard spentOf (bfaRl.1.sendBegin wRl0 aliceO
    [(bfaRl.2.assetId, [{ recipientId := bobRl.2.recipientId, assignment := .mintRight }])] false
    1 1
    (wRl0.now + 3600)) == .error (.noEvmRpcUrl 1)
/-- Bob's invoice for any assignment on the proxy, his wallet with no RPC URL. -/
def bobMr : Wallet × World × ReceiveData :=
  (bob1.blindReceive wRl0 none .any (wRl0.now + 86400) [endpoint] (online := some bobO))
    |>.toOption.get!
/-- A mint right paid to a proxy invoice. -/
def rightTo (d : ReceiveData) : Recipient :=
  { recipientId := d.recipientId, assignment := .mintRight, transportEndpoints := [endpoint]
    publicKey := some d.publicKey, expirationTimestamp := some d.expirationTimestamp }
def mrBegun : Wallet × SendBeginResult :=
  (onRl.1.sendBegin bobMr.2.1 onRl.2.1 [(bfaRl.2.assetId, [rightTo bobMr.2.2])] false 1 1
    (wRl0.now + 3600) (some endpoint)).toOption.get!
def mrEnded : Wallet × World × OperationResult :=
  (mrBegun.1.sendEnd bobMr.2.1 onRl.2.1 (mrBegun.1.signed mrBegun.2.psbt)).toOption.get!
def bobNoUrl : Refreshed := refreshed bobMr.1 mrEnded.2.1 bobO
def bobUrl : Wallet × Online × Result Unit :=
  bobNoUrl.1.goOnline bobNoUrl.2.1 (evmChains := chains)

-- Bob cannot read the list of a mint right Alice sends him: his refresh fails, the transfer waits
#guard reported bobNoUrl bobMr.2.2.batchTransferIdx
  == some ⟨none, some (.noEvmRpcUrl 1)⟩
-- online with the chain, he accepts it
#guard reported (refreshed bobUrl.1 bobNoUrl.2.1 bobUrl.2.1) bobMr.2.2.batchTransferIdx
  == some ⟨some .waitingConfirmations, none⟩
-- an RPC URL configured for a chain its node is not on is refused going online
#guard (bob1.goOnline wRl0 (evmChains := [(2, ⟨evmUrl, 5, 100⟩)])).2.2
  == .error (.evmChainIdMismatch 2 1)

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.RejectListWalletScenario
