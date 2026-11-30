import Rgb.Lib.Operations
import Rgb.Lib.StateMachine
import Rgb.Examples.Wallet

/-!
# Inflate, burn and link scenarios

Alice issues an IFA asset with 100 units, an inflation allowance of 50 and a link
right, then inflates, burns and links, each in one call and as a begin and an end.
The histories the wallet builds are checked against consensus with the IFA scripts.
-/

namespace Rgb.Examples.IfaOperations

open Rgb Rgb.Lib Rgb.Examples.WalletScenario

def ifaIssued : Wallet × DbAsset :=
  (alice3.issueAssetIfa 1700000700 "INF" "Inflatable" 0 [100] [50] (linkRight := true)).toOption.get!
def a0 : Wallet := ifaIssued.1
def inf : String := ifaIssued.2.id
def w0 : World := { world1 with now := 1700001000 }
def on0 : Wallet × Online × Result Unit := a0.goOnline w0
def a1 : Wallet := on0.1
def o : Online := on0.2.1

-- the allowance is not part of the balance; it is an inflation right
#guard a1.assetBalance inf == .ok ⟨100, 100, 100⟩
#guard ((a1.listUnspents w0.chain).flatMap (·.rgbAllocations)).any
  (·.assignment == .inflationRight 50)

/-! ## Inflate -/

def inflated : Wallet × World × OperationResult := (a1.inflate w0 o inf [30]).toOption.get!
def w1 : World := { inflated.2.1 with chain := inflated.2.1.chain.mine }
def a2 : Wallet := (inflated.1.refresh w1 o).toOption.get!.1

-- 30 new units on a new output; 20 of the allowance remain
#guard a2.assetBalance inf == .ok ⟨130, 130, 130⟩
#guard ((a2.listUnspents w1.chain).flatMap (·.rgbAllocations)).any
  (·.assignment == .inflationRight 20)
#guard ((a2.db.asset? inf).bind (·.knownCirculatingSupply)) == some 130
-- the history the wallet built is valid for the IFA scripts
def history : Consignment :=
  (a2.stock.consign (a2.contractIdOf? inf).get! [] [] [] true).toOption.get!.1
#guard (history.validate true Schemas.ifaRules (w1.chain.resolver .bitcoinRegtest) { chainNet := .bitcoinRegtest }) matches .ok _
-- inflation above the remaining allowance, zero amounts, empty lists, other schemas
#guard (a2.inflate w1 o inf [21]).map (·.2.2)
  == .error (.insufficientAssignments inf { inflation := 20 })
#guard (a2.inflate w1 o inf [0]) matches .error .invalidAmountZero
#guard (a2.inflate w1 o inf []) matches .error .noInflationAmounts
#guard (alice4.goOnline w0 |>.1.inflate w0 (alice4.goOnline w0).2.1 usdt [5]) matches .error (.unsupportedInflation .nia)

/-! ## Burn -/

def burned : Wallet × World × OperationResult := (a2.burn w1 o inf 40).toOption.get!
def w2 : World := { burned.2.1 with chain := burned.2.1.chain.mine }
def a3 : Wallet := (burned.1.refresh w2 o).toOption.get!.1

-- 40 destroyed: the burn spends exactly 40 after a split, the change stays
#guard a3.assetBalance inf == .ok ⟨90, 90, 90⟩
def history2 : Consignment :=
  (a3.stock.consign (a3.contractIdOf? inf).get! [] [] [] true).toOption.get!.1
#guard (history2.validate true Schemas.ifaRules (w2.chain.resolver .bitcoinRegtest) { chainNet := .bitcoinRegtest }) matches .ok _
#guard (a3.burn w2 o inf 0) matches .error .noBurnAmount
-- a reason that is not hex fails with the hex crate's text, on the UTF-8 bytes
#guard (a3.burn w2 o inf 5 (some "zz"))
  matches .error (.invalidBurnReason "not a hex string: Invalid character 'z' at position 0")
#guard (a3.burn w2 o inf 5 (some "abc"))
  matches .error (.invalidBurnReason "not a hex string: Odd number of digits")
#guard (a3.burn w2 o inf 5 (some "é"))
  matches .error (.invalidBurnReason "not a hex string: Invalid character 'Ã' at position 0")
#guard (a3.burn w2 o inf 5 (some "€"))
  matches .error (.invalidBurnReason "not a hex string: Odd number of digits")
#guard (a3.burn w2 o inf 5 (some "abcd")) matches .error (.invalidBurnReason "expected 32 bytes, got 2")
-- the reason is hex of either case
#guard (a3.burn w2 o inf 5 (some "ABCD"))
  matches .error (.invalidBurnReason "expected 32 bytes, got 2")
#guard (a3.burn w2 o inf 1000).map (·.2.2)
  == .error (.insufficientAssignments inf { fungible := 90 })
/-- The batch of an operation in a wallet, and the status of a batch. -/
def batchOf (w : Wallet) (t : Txid) : Nat := ((w.db.batchByTxid? t false).map (·.idx)).getD 0
def statusOf (w : Wallet) (i : Nat) : Option TransferStatus := (w.db.batch? i).map (·.status)
def burnIdx : Nat := batchOf burned.1 burned.2.2.txid
-- the burn spends 30 and 100 and records its change: what it burns is not change
#guard ((burned.1.db.assetTransfersOf burnIdx).map fun a =>
    (a.userDriven, (burned.1.db.coloringsOf a.idx).map fun c => (c.type, c.assignment)))
  == [(true, [(.input, .fungible 30), (.input, .fungible 100), (.change, .fungible 90)])]
#guard ((burned.1.listTransfers (.id inf)).map fun l =>
    (l.filter (·.kind == .burn)).map (·.assignments)) == .ok [[.fungible 90]]
-- its end builds the consignment proving it, carrying the burn, its hash on the burn's row
#guard ((burned.1.pending.find? (·.txid == burned.2.2.txid)).map fun p =>
    p.consignments.map fun (_, c) => c.bundles.any fun wb =>
      wb.bundle.knownTransitions.any (·.transition.transitionType == Schemas.tsBurn))
  == some [true] &&
  (burned.1.db.transfersOfBatch burnIdx).map
    (fun t => (t.requestedAssignment, t.consignmentHash.isSome))
    == [(some (.fungible 40), true)]

/-! ## Link -/

def child : Wallet × DbAsset :=
  (a3.issueAssetIfa w2.now "KID" "Child" 0 [5] [] (linkedFrom := some inf)).toOption.get!
def a4 : Wallet := child.1
def kid : String := child.2.id
def linked : Wallet × World × OperationResult := (a4.link w2 o inf kid).toOption.get!

-- the link right is spent and the asset records its link
#guard ((linked.1.db.asset? inf).bind (·.linkedToContract)) == some kid
/-- Whether a wallet lists a settled link right of the asset. -/
def listsLinkRight (w : Wallet) (c : Chain) : Bool :=
  ((w.listUnspents c).flatMap (·.rgbAllocations)).any fun a =>
    a.assetId == some inf && a.assignment == .linkRight && a.settled
-- while the link waits for confirmations its spent link right is listed, as settled
#guard listsLinkRight linked.1 linked.2.1.chain
-- linking to itself, to an unknown contract, or to one not issued linked from this asset
#guard (a4.link w2 o inf inf) matches .error .cannotLinkToItself
#guard (a4.link w2 o inf "rgb:unknown") matches .error (.unknownLinkedContract _)
#guard (a4.link w2 o kid inf) matches .error (.invalidLinkedContract _ _)
-- a second link needs a second right
def w3 : World := { linked.2.1 with chain := linked.2.1.chain.mine }
def linkSettled : Wallet := (linked.1.refresh w3 o).toOption.get!.1
#guard (linkSettled.link w3 o inf kid).map (·.2.2) == .error (.insufficientAssignments inf {})
-- once the link settles, its spent link right is not listed
#guard !listsLinkRight linkSettled w3.chain

/-! ## Begin and end -/

def burnBegun : Wallet × PendingOp := (a2.burnBegin w1 o inf 40).toOption.get!
def burnBegunIdx : Nat := batchOf burnBegun.1 burnBegun.2.txid
def burnEnded : Result (Wallet × World × OperationResult) :=
  burnBegun.1.burnEnd w1 o burnBegun.2.txid
-- a begin that is not a dry run saves the operation as initiated, its inputs reserved
#guard statusOf burnBegun.1 burnBegunIdx == some .initiated &&
  burnBegun.1.db.reservedColored == burnBegun.2.tx.inputs.map (·.prevout)
-- its end broadcasts it, releases the inputs and gives the burn's row its consignment hash
#guard burnEnded.map (fun (w, _, r) => (r.batchTransferIdx == burnBegunIdx,
    statusOf w burnBegunIdx, w.db.reservedColored,
    (w.db.transfersOfBatch burnBegunIdx).map (·.consignmentHash.isSome)))
  == .ok (true, some .waitingConfirmations, [], [true])
/-- What an end gives. -/
def endOf (r : Result (Wallet × World × OperationResult)) : Result OperationResult :=
  r.map (·.2.2)
-- an operation that ended cannot end again, one cannot end as another, an unknown one not at all
#guard (match burnEnded with
    | .ok (w, world, _) => endOf (w.burnEnd world o burnBegun.2.txid)
    | .error e => .error e) == .error (.cannotEndTransfer (toString burnBegun.2.txid))
#guard endOf (burnBegun.1.inflateEnd w1 o burnBegun.2.txid)
  == .error (.wrongOperation (toString burnBegun.2.txid))
#guard endOf (a2.burnEnd w1 o burned.2.2.txid)
  == .error (.unknownTransfer (toString burned.2.2.txid))
/-- A link begun as a dry run, to a contract the wallet does not check. -/
def linkDry : Wallet × PendingOp :=
  (a2.linkBegin w1 o inf "rgb:other" (skipContractChecks := true) (dryRun := true)).toOption.get!
-- a dry run saves nothing; its end saves the link waiting for confirmations and records it
#guard (linkDry.1.db.batchByTxid? linkDry.2.txid false).isNone &&
  linkDry.1.db.reservedColored.isEmpty
#guard (linkDry.1.linkEnd w1 o linkDry.2.txid).map (fun (w, _, r) =>
    (statusOf w r.batchTransferIdx, (w.db.asset? inf).bind (·.linkedToContract),
      (w.db.transfersOfBatch r.batchTransferIdx).map (·.consignmentHash.isSome)))
  == .ok (some .waitingConfirmations, some "rgb:other", [true])
-- an inflation's rows carry no consignment hash: it has no consignment
#guard (inflated.1.db.transfersOfBatch (batchOf inflated.1 inflated.2.2.txid)).map
  (·.consignmentHash) == [none]
-- the status machine has both starts of an operation
#guard edges.any (fun e => e.trigger == .operationBegin && e.src.isNone && e.dst == .initiated) &&
  edges.any (fun e => e.trigger == .operationEnd && e.src.isNone && e.dst == .waitingConfirmations)

/-! ## Listing -/

-- the issuance, the inflation, the burn and the link are listed with their kinds
#guard (linked.1.transferStatuses inf).map (·.2.2) == [.issuance, .inflation, .burn, .link]
-- each with what it asked for; the inflation pays an output of the wallet, as a recipient
#guard ((linked.1.listTransfers (.id inf)).map fun l => l.map (·.requestedAssignment))
  == .ok [none, some (.fungible 30), some (.fungible 40), some .linkRight]
#guard ((a2.listTransfers (.id inf)).map fun l => l.map (·.receiveUtxo))
  == .ok [none, some ⟨inflated.2.2.txid, 1⟩]

end Rgb.Examples.IfaOperations
