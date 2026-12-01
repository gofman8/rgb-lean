import Rgb.Examples.Mint

/-!
# Reject lists in wallet operations

Alice issues an IFA asset of 30 and 100 with an inflation right of 50, its reject list at
`rlUrl`. A burn, an inflation and a send leave out the inputs the list rejects and select inputs
again for what they need and the rejected state, failing when the rest does not cover it. Bob
refuses a transfer paying him state whose history the list rejects, unless an allowed opout
shields it. Then a BFA mint: a receiver checking a mint refuses it when the list rejects what it
pays, but a mint it checked before is accepted whatever the list says later.
-/

namespace Rgb.Examples.RejectListWalletScenario

open Rgb Rgb.Lib Rgb.Lib.Evm Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
  Rgb.Examples.ProxyTransferScenario Rgb.Examples.MintScenario

def rlUrl : String := "https://rl.test/rj"
def rlUtxos : Wallet × World × Nat := (alice5.createUtxos world2 aliceO false).toOption.get!
def rlW0 : World := { rlUtxos.2.1 with chain := rlUtxos.2.1.chain.mine }
def rlIssued : Wallet × DbAsset :=
  (rlUtxos.1.issueAssetIfa rlW0.now "RJ" "Rejectable" 0 [30, 100] [50]
    (rejectListUrl := some rlUrl)).toOption.get!
def rj : String := rlIssued.2.id
def aliceRl : Wallet := rlIssued.1
/-- The opout holding a state in a wallet's stash. -/
def opoutOf (w : Wallet) (st : AllocatedState) : Opout :=
  ((w.stock.allocs.find? (·.state == st)).map (·.opout)).getD default
def o30 : Opout := opoutOf aliceRl (.amount 30)
def o100 : Opout := opoutOf aliceRl (.amount 100)
def o50 : Opout := opoutOf aliceRl (.amount 50)
/-- The world with the list serving `body`. -/
def wr (body : String) : World := rlW0.withRejectList rlUrl body
def spentOf (r : Result (Wallet × PendingOp)) : Result (List (String × Outpoint × Assignment)) :=
  r.map (·.2.spent)
def fungible (n : Nat) : AssignmentsCollection := { fungible := n }

/-! ## Burn and inflate -/

-- with nothing rejected a burn of 20 spends the 30, the smallest
#guard (spentOf (aliceRl.burnBegin (wr "") aliceO rj 20)).map (·.map (·.2.2))
  == .ok [.fungible 30]
def burn20 : Result (Wallet × PendingOp) := aliceRl.burnBegin (wr (toString o30)) aliceO rj 20
-- the 30 rejected, the selection runs again for 50: the burn spends the 100, the 30 moves along
#guard (burn20.map fun (_, op) => (op.spent.map (·.2.2), op.extra.map (·.2.2.1), op.changes.map
    (·.2.1))) == .ok ([.fungible 100], [.fungible 30], [.fungible 80])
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

/-! ## Send -/

def bobRl : Wallet × ReceiveData :=
  received (bob1.blindReceive rlW0 none (.fungible 20) (rlW0.now + 86400))
def toBobRl (n : UInt64) : Recipient :=
  { recipientId := bobRl.2.recipientId, assignment := .fungible n }
def sendWith (body : String) (n : UInt64) : Result (Wallet × PendingOp) :=
  aliceRl.sendBegin (wr body) aliceO [(rj, [toBobRl n])] false 1 1 (rlW0.now + 3600)

-- the 30 rejected, a send of 20 spends the 100
#guard (spentOf (sendWith (toString o30) 20)).map (·.map (·.2.2)) == .ok [.fungible 100]
-- one of 101 fails
#guard spentOf (sendWith (toString o30) 101) == .error (.insufficientAssignments rj (fungible 130))
#guard spentOf (aliceRl.sendBegin rlW0 aliceO [(rj, [toBobRl 20])] false 1 1 (rlW0.now + 3600))
  == .error (.rejectListService s!"error sending request for url ({rlUrl})")

/-! ## Receive -/

def rlBegun : Wallet × PendingOp := (sendWith (toString o30) 20).toOption.get!
def rlEnded : Wallet × World × List (String × Consignment) :=
  (rlBegun.1.sendEnd (wr (toString o30)) aliceO rlBegun.2.txid).toOption.get!
def rlCons : Consignment := (rlEnded.2.2.headD default).2
/-- The opout paying Bob: the first output of the transition spending the 100. -/
def paid : Opout := ((rlCons.bundles.flatMap (·.bundle.knownTransitions)).find?
  (·.transition.inputs.toList.contains o100)).map (⟨·.opid, Schemas.osAsset, 0⟩) |>.getD default
/-- Bob's out-of-band receive with the list serving `body`: the status of his receive. -/
def bobGets (body : String) : Result (List (Option TransferStatus)) :=
  (bobRl.1.provideOutOfBandConsignment (rlEnded.2.1.withRejectList rlUrl body) bobO rlCons).map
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
#guard (bobRl.1.provideOutOfBandConsignment { rlEnded.2.1 with rejectListServers := [] } bobO
    rlCons).map (fun _ => ())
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
def bfaRl : Wallet × DbAsset :=
  (alice5.issueAssetBfa wRl0.now "₿RJ" "Rejectable" 0 3 1 bridgeHex
    (rejectListAddress := some rlHex)).toOption.get!
def onRl : Wallet × Online × Result Unit := bfaRl.1.goOnline wRl0 (evmChains := chains)
def rcvRl : Wallet × World × ReceiveData := bobInvoice bobM wRl0 500
def mRl : Wallet × World × Wallet.MintBeginResult :=
  (onRl.1.mintBegin rcvRl.2.1 onRl.2.1 bfaRl.2.id (toMint rcvRl.2.2 500) 80 1 1 endpoint)
    |>.toOption.get!
/-- The output of the mint paying Bob. -/
def minted : Opout := ⟨mRl.2.2.opid, Schemas.osAsset, 0⟩
def lockRl : LockId := LockId.of mRl.2.2.opid mRl.2.2.op.txid
def rejectMinted : List RejectListRecord := [⟨minted, true, 46⟩]
def bobIdx : Nat := rcvRl.2.2.batchTransferIdx

-- the mint begins: its mint right is not rejected
#guard mRl.2.2.op.spent.map (·.2.2) == [.mintRight]
-- checking a mint whose lock is not recorded, Bob refuses one the list rejects
def bobRefuses : Refreshed :=
  refreshed rcvRl.1 (withLedger mRl.2.1 (ledgerRl 50 45 rejectMinted)) bobMO
#guard reported bobRefuses bobIdx == some ⟨some .failed, none⟩
-- a mint he checked before the list rejected it completes: its lock may have been made
def bobChecks : Refreshed := refreshed rcvRl.1 (withLedger mRl.2.1 (ledgerRl 50 45 [])) bobMO
#guard reported bobChecks bobIdx == some ⟨none, none⟩ &&
  (bobChecks.1.getReceivedMint rcvRl.2.2.recipientId).length == 1
def bobAccepts : Refreshed := refreshed bobChecks.1
  (withLedger bobChecks.2.1 (ledgerRl 60 55 rejectMinted [⟨lockRl, 500, 52⟩] 500)) bobMO
#guard reported bobAccepts bobIdx == some ⟨some .waitingBroadcast, none⟩
-- so does one whose lock is recorded when he checks it
def bobRecorded : Refreshed := refreshed rcvRl.1
  (withLedger mRl.2.1 (ledgerRl 55 50 rejectMinted [⟨lockRl, 500, 52⟩] 500)) bobMO
#guard reported bobRecorded bobIdx == some ⟨none, none⟩ &&
  (bobRecorded.1.getReceivedMint rcvRl.2.2.recipientId).length == 1

end Rgb.Examples.RejectListWalletScenario
