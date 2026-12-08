import Rgb.Lib.Operations
import Rgb.Lib.StateMachine
import Rgb.Examples.Wallet

/-!
# Inflate, burn and link scenarios

Alice issues an IFA asset with 100 units, an inflation allowance of 50 and a link
right, then inflates, burns and links, each in one call and as a begin and an end.
The histories the wallet builds are checked against consensus with the IFA scripts,
and the statuses of each operation against the status machine.
-/

namespace Rgb.Examples.IfaOperations

open Rgb Rgb.Lib Rgb.Examples.WalletScenario

def ifaIssued : Wallet × AssetIFA :=
  (alice3.issueAssetIfa 1700000700 "INF" "Inflatable" 0 [100] [50] (linkRight := true)).toOption.get!
def a0 : Wallet := ifaIssued.1
def inf : String := ifaIssued.2.assetId
def w0 : World := { world1 with now := 1700001000 }
def on0 : Wallet × Online × Result Unit := a0.goOnline w0
def a1 : Wallet := on0.1
def o : Online := on0.2.1

-- the allowance is not part of the balance; it is an inflation right
#guard a1.assetBalance inf == .ok ⟨100, 100, 100⟩
#guard ((a1.listUnspents).flatMap (·.rgbAllocations)).any
  (·.assignment == .inflationRight 50)

/-! ## Inflate -/

def inflated : Wallet × World × OperationResult := (a1.inflate w0 o inf [30]).toOption.get!
def w1 : World := { inflated.2.1 with chain := inflated.2.1.chain.mine }
def a2 : Wallet := (inflated.1.refresh w1 o).toOption.get!.1

-- 30 new units on a new output; 20 of the allowance remain
#guard a2.assetBalance inf == .ok ⟨130, 130, 130⟩
#guard ((a2.listUnspents).flatMap (·.rgbAllocations)).any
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
/-- The batch of an operation in a wallet. -/
def batchOf (w : Wallet) (t : Txid) : Nat := ((w.db.batchByTxid? t false).map (·.idx)).getD 0
def burnIdx : Nat := batchOf burned.1 burned.2.2.txid
-- the burn spends 30 and 100 and records its change: what it burns is not change
#guard ((burned.1.db.assetTransfersOf burnIdx).map fun a =>
    (a.userDriven, (burned.1.db.coloringsOf a.idx).map fun c => (c.type, c.assignment)))
  == [(true, [(.input, .fungible 30), (.input, .fungible 100), (.change, .fungible 90)])]
#guard ((burned.1.listTransfers burned.2.1 (.id inf)).map fun l =>
    (l.filter (·.kind == .burn)).map (·.assignments)) == .ok [[.fungible 90]]
/-- The consignments wallet `w` keeps in `world` with the operation of transaction `t`. -/
def keptOf (w : Wallet) (world : World) (t : Txid) : List (String × Consignment) :=
  (world.filesOf w.fingerprint).sentConsignments t
/-- The hash of each consignment, as a transfer row records it. -/
def hashesOf (cs : List (String × Consignment)) : List (Option String) :=
  cs.map fun (_, c) => some (ProxyCrypto.Payload.consignment c).hash
/-- Whether each consignment is valid for the IFA scripts on the chain of `world`. -/
def validOn (cs : List (String × Consignment)) (world : World) : List Bool :=
  cs.map fun (_, c) => (c.validate true Schemas.ifaRules (world.chain.resolver .bitcoinRegtest)
    { chainNet := .bitcoinRegtest }) matches .ok _
def burnCons : List (String × Consignment) := keptOf burned.1 burned.2.1 burned.2.2.txid
-- its end builds the consignment proving it, carrying the burn, valid once the burn is mined;
-- its hash is on the burn's row
#guard burnCons.map (fun (a, c) => (a, c.bundles.any fun wb =>
    wb.bundle.knownTransitions.any (·.transition.transitionType == Schemas.tsBurn)))
  == [(inf, true)] && validOn burnCons w2 == [true] &&
  (burned.1.db.transfersOfBatch burnIdx).map (·.requestedAssignment) == [some (.fungible 40)] &&
  (burned.1.db.transfersOfBatch burnIdx).map (·.consignmentHash) == hashesOf burnCons

/-! ## Link -/

def child : Wallet × AssetIFA :=
  (a3.issueAssetIfa w2.now "KID" "Child" 0 [5] [] (linkedFrom := some inf)).toOption.get!
def a4 : Wallet := child.1
def kid : String := child.2.assetId
def linked : Wallet × World × OperationResult := (a4.link w2 o inf kid).toOption.get!

-- the link right is spent and the asset records its link
#guard ((linked.1.db.asset? inf).bind (·.linkedToContract)) == some kid
/-- Whether a wallet lists a settled link right of the asset. -/
def listsLinkRight (w : Wallet) : Bool :=
  ((w.listUnspents).flatMap (·.rgbAllocations)).any fun a =>
    a.assetId == some inf && a.assignment == .linkRight && a.settled
-- while the link waits for confirmations its spent link right is listed, as settled
#guard listsLinkRight linked.1
-- linking to text that is not a contract id, to itself (its id read without the prefix), to an
-- unknown contract (named by its id's text), or to one not issued linked from this asset
#guard (a4.link w2 o inf "rgb:unknown").map (·.2.2) == .error (.invalidContractId "rgb:unknown")
#guard (a4.link w2 o inf inf) matches .error .cannotLinkToItself
#guard (a4.link w2 o inf (inf.drop 4).toString) matches .error .cannotLinkToItself
#guard (a4.link w2 o inf "0000-abcd").map (·.2.2) == .error (.unknownLinkedContract "rgb:0000abcd")
#guard (a4.link w2 o kid inf) matches .error (.invalidLinkedContract _ _)
-- a second link needs a second right
def w3 : World := { linked.2.1 with chain := linked.2.1.chain.mine }
def linkSettled : Wallet := (linked.1.refresh w3 o).toOption.get!.1
#guard (linkSettled.link w3 o inf kid).map (·.2.2) == .error (.insufficientAssignments inf {})
-- once the link settles, its spent link right is not listed
#guard !listsLinkRight linkSettled
/-- The contract id of asset `id` in `w`'s stash. -/
def cidOf (w : Wallet) (id : String) : ContractId := (w.contractIdOf? id).getD default
/-- The one contract id the global of type `ty` of asset `id` holds in `w`'s stash. -/
def linkOf (w : Wallet) (id : String) (ty : GlobalStateType) : Option ContractId :=
  match w.stock.globalValues (cidOf w id) ty with
  | [⟨.contractId d⟩] => some ⟨d⟩
  | _ => none
-- the child's genesis and the link hold each other's contract id: they link as parent and
-- child (`validate_contracts_link`), and not the other way round
#guard linkOf linkSettled kid Schemas.gsLinkedFromContract == some (cidOf linkSettled inf)
#guard validateContractsLink (linkOf linkSettled inf Schemas.gsLinkedToContract)
  (linkOf linkSettled kid Schemas.gsLinkedFromContract) (cidOf linkSettled inf)
  (cidOf linkSettled kid) == .ok ()
#guard validateContractsLink (linkOf linkSettled kid Schemas.gsLinkedToContract)
  (linkOf linkSettled inf Schemas.gsLinkedFromContract) (cidOf linkSettled kid)
  (cidOf linkSettled inf) == .error .noValue

/-! ## Begin and end -/

def infBegun : Wallet × InflateBeginResult := (a1.inflateBegin w0 o inf [30]).toOption.get!
def infBegunIdx : Nat := batchOf infBegun.1 infBegun.2.txid
def infEnded : Result (Wallet × World × OperationResult) :=
  infBegun.1.inflateEnd w0 o (infBegun.1.signed infBegun.2.psbt)
-- a begin that is not a dry run saves the operation as initiated, its inputs reserved; the known
-- supply waits for the end
#guard statusOf infBegun.1 infBegunIdx == some .initiated &&
  infBegun.1.db.reservedColored == infBegun.2.psbt.tx.inputs.map (·.prevout) &&
  (infBegun.1.db.asset? inf).bind (·.knownCirculatingSupply) == some 100
-- its end broadcasts it as the same batch, releases the inputs and raises the known supply
#guard infEnded.map (fun (w, _, r) => (r.batchTransferIdx == infBegunIdx,
    statusOf w infBegunIdx, w.db.reservedColored,
    (w.db.asset? inf).bind (·.knownCirculatingSupply)))
  == .ok (true, some .waitingConfirmations, [], some 130)
def burnBegun : Wallet × BurnBeginResult := (a2.burnBegin w1 o inf 40).toOption.get!
def burnBegunIdx : Nat := batchOf burnBegun.1 burnBegun.2.txid
def burnEnded : Result (Wallet × World × OperationResult) :=
  burnBegun.1.burnEnd w1 o (burnBegun.1.signed burnBegun.2.psbt)
-- so does a burn's begin
#guard statusOf burnBegun.1 burnBegunIdx == some .initiated &&
  burnBegun.1.db.reservedColored == burnBegun.2.psbt.tx.inputs.map (·.prevout)
-- its end also gives the burn's row the hash of the consignment it keeps
#guard burnEnded.map (fun (w, world, r) => (r.batchTransferIdx == burnBegunIdx,
    statusOf w burnBegunIdx, w.db.reservedColored,
    (w.db.transfersOfBatch burnBegunIdx).map (·.consignmentHash)
      == hashesOf (keptOf w world burnBegun.2.txid)))
  == .ok (true, some .waitingConfirmations, [], true)
/-- What an end gives. -/
def endOf (r : Result (Wallet × World × OperationResult)) : Result OperationResult :=
  r.map (·.2.2)
-- an operation that ended cannot end again, one cannot end as another, an unknown one not at all
#guard (match burnEnded with
    | .ok (w, world, _) => endOf (w.burnEnd world o (burnBegun.1.signed burnBegun.2.psbt))
    | .error e => .error e) == .error (.cannotEndTransfer (toString burnBegun.2.txid))
#guard endOf (burnBegun.1.inflateEnd w1 o (burnBegun.1.signed burnBegun.2.psbt))
  == .error (.wrongOperation (toString burnBegun.2.txid))
#guard endOf (a2.burnEnd w1 o (burnBegun.1.signed burnBegun.2.psbt))
  == .error (.unknownTransfer (toString burnBegun.2.txid))
/-- A link begun as a dry run, to a contract the wallet does not check, then ended. -/
def linkDry : Wallet × LinkBeginResult :=
  (a2.linkBegin w1 o inf "0000-abcd" (skipContractChecks := true) (dryRun := true)).toOption.get!
def linkDryEnded : Result (Wallet × World × OperationResult) :=
  linkDry.1.linkEnd w1 o (linkDry.1.signed linkDry.2.psbt)
-- a dry run saves nothing; its end saves the link waiting for confirmations and records it, its
-- row with the hash of the consignment it keeps, valid once the link is mined
#guard (linkDry.1.db.batchByTxid? linkDry.2.txid false).isNone &&
  linkDry.1.db.reservedColored.isEmpty
#guard linkDryEnded.map (fun (w, world, r) =>
    (statusOf w r.batchTransferIdx, (w.db.asset? inf).bind (·.linkedToContract),
      (w.db.transfersOfBatch r.batchTransferIdx).map (·.consignmentHash)
        == hashesOf (keptOf w world linkDry.2.txid),
      validOn (keptOf w world linkDry.2.txid) { world with chain := world.chain.mine }))
  == .ok (some .waitingConfirmations, some "rgb:0000abcd", true, [true])
-- a contract the wallet does not know is linked by a contract id holding its text, which the
-- child does not link from
#guard linkDryEnded.map (fun (w, _) => linkOf w inf Schemas.gsLinkedToContract)
  == .ok (some (assetIdContract "rgb:0000abcd"))
#guard linkDryEnded.map (fun (w, _) =>
    validateContractsLink (linkOf w inf Schemas.gsLinkedToContract)
      (linkOf linkSettled kid Schemas.gsLinkedFromContract) (cidOf w inf) (cidOf linkSettled kid))
  == .ok (.error .valueMismatch)
-- an inflation's rows carry no consignment hash: it has no consignment
#guard (inflated.1.db.transfersOfBatch (batchOf inflated.1 inflated.2.2.txid)).map
  (·.consignmentHash) == [none]
-- the status machine has both starts of an operation
#guard edges.any (fun e => e.trigger == .operationBegin && e.src.isNone && e.dst == .initiated) &&
  edges.any (fun e => e.trigger == .operationEnd && e.src.isNone && e.dst == .waitingConfirmations)

/-! ## The paths taken are allowed by the status machine -/

/-- An end's wallet, then that wallet refreshed after a block. -/
def afterEnd (r : Result (Wallet × World × OperationResult)) : List Wallet :=
  match r with
  | .ok (w, world, _) =>
    w :: ((w.refresh { world with chain := world.chain.mine } o).toOption.map (·.1)).toList
  | .error _ => []
-- an operation in one call is saved by its end, waiting for confirmations
#guard follows (batchOf inflated.1 inflated.2.2.txid) [inflated.1, a2]
    [.waitingConfirmations, .settled] &&
  follows burnIdx [burned.1, a3] [.waitingConfirmations, .settled] &&
  follows (batchOf linked.1 linked.2.2.txid) [linked.1, linkSettled]
    [.waitingConfirmations, .settled]
-- the inflation and the burn begun, then ended; the link begun as a dry run, then ended
#guard follows infBegunIdx (infBegun.1 :: afterEnd infEnded)
    [.initiated, .waitingConfirmations, .settled] &&
  follows burnBegunIdx (burnBegun.1 :: afterEnd burnEnded)
    [.initiated, .waitingConfirmations, .settled] &&
  follows ((linkDryEnded.toOption.map (·.2.2.batchTransferIdx)).getD 0)
    (linkDry.1 :: afterEnd linkDryEnded) [.waitingConfirmations, .settled]

/-! ## Listing -/

-- the issuance, the inflation, the burn and the link are listed with their kinds
#guard (linked.1.transferStatuses inf).map (·.2.2) == [.issuance, .inflation, .burn, .link]
-- each with what it asked for; the inflation pays an output of the wallet, as a recipient
#guard ((linked.1.listTransfers linked.2.1 (.id inf)).map fun l => l.map (·.requestedAssignment))
  == .ok [none, some (.fungible 30), some (.fungible 40), some .linkRight]
#guard ((a2.listTransfers w1 (.id inf)).map fun l => l.map (·.receiveUtxo))
  == .ok [none, some ⟨inflated.2.2.txid, 1⟩]

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.IfaOperations
