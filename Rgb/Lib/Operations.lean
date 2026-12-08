import Rgb.Lib.Refresh

/-!
# Inflate, burn, link and the preparation of a mint

Single-asset operations of the IFA and BFA schemas. Each spends the wallet's own state. A begin
selects the inputs and builds and colors the witness transaction as a send does
(`colorOperation`); unless it is a dry run, it saves the operation as initiated, its inputs
reserved. Inflate, burn and link need no counterparty: their end broadcasts the operation, which
then settles with confirmations; the all-in-one call begins as a dry run, then ends.
* **inflate** (IFA): spends inflation rights, issues new supply to new colored outputs of the
  witness, and keeps the remaining allowance as change;
* **burn** (IFA, BFA): destroys an amount, recorded as `burnedAsset`; with change, a side
  transition first splits the inputs so that the burn spends exactly the burned amount;
* **link** (IFA, BFA): spends the link right and records the linked contract;
* **mint** (BFA): spends one mint right and assigns the minted amount to a recipient; its begin
  and end are in `Rgb.Lib.Mint`.

A burn's and a link's end builds the consignment proving the operation, kept with it, its hash
on the operation's row; an inflation has none.
-/

namespace Rgb.Lib

namespace Wallet

/-- Prepare an operation on one asset (`prepare_single_asset_psbt`): the witness transaction pays
`outs` (the recipients' outputs) and is colored by `colorOperation`; unless a dry run, it is
saved as initiated, its inputs reserved unless another operation reserved one, then the sender
endpoint read. Only a mint has a counterparty, hence a sender endpoint and an operation key;
none has an expiration. Inputs the asset's reject list rejects are left out, the inputs selected
again for `need` and their state, until none is rejected. -/
def prepareOperation (w : Wallet) (assetId : String) (spend : AssetSpend)
    (need : AssignmentsCollection) (main : MainTransition) (recipients : List LocalRecipient)
    (outs : List TxOut) (feeRate minConfirmations : Nat) (senderEndpoint : Option String := none)
    (opKey : Option ProxyCrypto.SecretKey := none) (dryRun : Bool := false) :
    Net (Wallet × PendingOp) := do
  let world ← get
  let now := world.now
  let some cid := w.contractIdOf? assetId | throw (.assetNotFound assetId)
  let mut spend := spend
  let mut needed := need
  let mut rejected : List Opout := []
  let mut lists : RejectLists := []
  let mut prepared : Option (Colored × Fascia × Option Nat) := none
  let mut w := w
  for _ in List.range w.rejectRetries do
    let (changeScript, w') ← w.coloredOutputAddressN
    w := w'
    let (tx0, _) ←
      w.buildColoredTx spend.inputs (⟨0, .opReturn none⟩ :: outs) changeScript feeRate
        (some now)
    let changeVout :=
      if tx0.outputs.length > 1 + outs.length then some (1 + outs.length) else none
    let plan : AssetPlan :=
      { assetId, cid, recipients, inputs := spend.inputs.map (·.outpoint), need, needed }
    let colored ← w.colorOperation now tx0 changeVout main [plan] rejected
    Net.ofResult (pushedTransitionsFit colored.bundles)
    let committed := colored.bundles.map fun (c, ts) => (c, TransitionBundle.ofTransitions ts)
    let fascia ← Net.ofResult ((commitBundles tx0 committed now.toUInt64).mapError fun e =>
      .internal s!"Error creating RGB commitment: {e.message}")
    -- the stripped PSBT must parse back before anything is saved (`check_psbt_parsable`)
    Net.ofResult (checkPsbtParsable (w.psbtOf fascia.sealWitness.tx) false)
    let (found, lists') ← w.rejectedInputs world main fascia [plan] colored lists
    lists := lists'
    match found with
    | none =>
      prepared := some (colored, fascia, changeVout)
      break
    | some (_, rs) =>
      -- selected again from scratch, for the need increased by the rejected state
      needed := rs.foldl (fun c (o, st) => c.addState o.ty st) needed
      rejected := rejected ++ rs.map (·.1)
      let (s', _) ← selectInputs assetId needed (w.inputUnspents (some now)) {}
        (maxInputAllocations main.kind)
      spend := s'
  let some (colored, fascia, changeVout) := prepared
    | throw (.internal "reject list retries exhausted")
  let tx := fascia.sealWitness.tx
  -- the txid naming the operation is that of the extracted PSBT (`prepare_transfer_psbt`)
  discard <| extractSigned (w.psbtOf tx)
  let btcChange := changeVout.map fun v =>
    (v, ((tx.outputAt? v.toUInt32).map (·.value.toNat)).getD 0)
  let op : PendingOp :=
    { txid := tx.txid, tx, fascia := some fascia, main, minConfirmations
      recipients := [(assetId, recipients)], senderTransportEndpoint := senderEndpoint
      operationSecretKey := opKey.map (·.seed), createdAt := now, spent := colored.spent
      changes := colored.changes, extra := colored.extra, btcChange }
  w := { w with pending := (w.pending.filter (·.txid != tx.txid)) ++ [op] }
  if !dryRun then
    w.db.checkReservable tx
    -- the sender endpoint is read as the transfer rows are saved, after the inputs are reserved
    if let some e := senderEndpoint then discard (TransportEndpoint.new e)
  return (if dryRun then w else saveTransfers w op .initiated, op)

/-- `inflate_begin` without the online check: the asset checks in rgb-lib's order, the inflation
rights to spend, then a new colored output per amount, each with an even share of the inputs'
sats (at least dust). -/
def inflateBeginImpl (w : Wallet) (assetId : String) (amounts : List Nat)
    (feeRate minConfirmations : Nat) (dryRun : Bool) : Net (Wallet × PendingOp) := do
  let now ← Net.now
  let a ← w.asset? assetId
  w.checkSchemaSupport a.schema
  if !a.schema.supportsInflation then throw (.unsupportedInflation a.schema)
  let total ← totalInflationAmount amounts (a.knownCirculatingSupply.getD a.initialSupply)
  if total == 0 then throw .noInflationAmounts
  checkFeeRate feeRate
  let need : AssignmentsCollection := { inflation := total }
  let (spend, _) ← selectInputs assetId need (w.inputUnspents (some now)) {}
    (maxInputAllocations .inflate)
  let btcIn := (spend.inputs.map (·.btcAmount)).sum
  let mut w := w
  let mut outs : List TxOut := []
  let mut lrs : List LocalRecipient := []
  -- each amount is issued to a new colored output (never reused), a witness recipient
  for (amt, i) in amounts.zipIdx do
    let (s, w') ← w.newColoredAddressN
    w := w'
    let sats := max (btcIn / amounts.length) (dustLimit s)
    outs := outs ++ [⟨sats.toUInt64, s⟩]
    let some rid := (Beneficiary.witnessVout s).recipientId? w.chainNet
      | throw (.internal "script without an address payload")
    lrs := lrs ++ [{ recipientId := rid
                     beneficiary := .witnessVout s, assignment := .fungible amt.toUInt64
                     vout := some (i + 1), amountSat := sats, blinding := now.toUInt64 + i.toUInt64
                     encryption := .unsupported }]
  w.prepareOperation assetId spend need .inflate lrs outs feeRate minConfirmations
    (dryRun := dryRun)

/-- `burn_begin` without the online check: the asset checks and the reason, a 32-byte hex
string, in rgb-lib's order, then the inputs holding the amount. -/
def burnBeginImpl (w : Wallet) (assetId : String) (amount : Nat)
    (reason : Option String) (feeRate minConfirmations : Nat) (dryRun : Bool) :
    Net (Wallet × PendingOp) := do
  let now ← Net.now
  let a ← w.asset? assetId
  w.checkSchemaSupport a.schema
  if !a.schema.supportsBurn then throw (.unsupportedBurn a.schema)
  if amount == 0 then throw .noBurnAmount
  let r ← match reason with
    | none => pure none
    | some h =>
      match Hex.decode h with
      | .error e => throw (.invalidBurnReason s!"not a hex string: {e}")
      | .ok b =>
        if b.length != 32 then throw (.invalidBurnReason s!"expected 32 bytes, got {b.length}")
        else pure (some b)
  checkFeeRate feeRate
  let need : AssignmentsCollection := { fungible := amount }
  let (spend, _) ← selectInputs assetId need (w.inputUnspents (some now)) {}
    (maxInputAllocations .burn)
  w.prepareOperation assetId spend need (.burn amount r) [] [] feeRate minConfirmations
    (dryRun := dryRun)

/-- `link_begin` without the online check: the asset and the contract to link to (its id read by
`ContractId::from_str`, then its text) are checked in rgb-lib's order, then the input holding the
link right. -/
def linkBeginImpl (w : Wallet) (assetId linkedTo : String)
    (skipContractChecks : Bool) (feeRate minConfirmations : Nat) (dryRun : Bool) :
    Net (Wallet × PendingOp) := do
  let now ← Net.now
  let a ← w.asset? assetId
  w.checkSchemaSupport a.schema
  if !a.schema.supportsLink then throw (.unsupportedLink a.schema)
  let some linkedTo := contractIdText? linkedTo | throw (.invalidContractId linkedTo)
  if linkedTo == a.id then throw .cannotLinkToItself
  if !skipContractChecks then
    let some other := w.db.asset? linkedTo | throw (.unknownLinkedContract linkedTo)
    if other.linkedFromContract != some assetId then
      throw (.invalidLinkedContract linkedTo s!"it has not been issued linked from contract {assetId}")
  checkFeeRate feeRate
  let need : AssignmentsCollection := { link := true }
  let (spend, _) ← selectInputs assetId need (w.inputUnspents (some now)) {}
    (maxInputAllocations .link)
  w.prepareOperation assetId spend need (.link linkedTo) [] [] feeRate minConfirmations
    (dryRun := dryRun)

/-- A begin as an API call: online first; a backup misses an operation saved by a non-dry-run
begin. Gives the operation and the batch transfer it saved. -/
def operationBegin (w : Wallet) (world : World) (o : Online) (dryRun : Bool)
    (impl : Wallet → Net (Wallet × PendingOp)) :
    Result (Wallet × PendingOp × Option Nat) := do
  w.checkOnline o
  let (w, op) ← ((impl w).exec world).1
  let w := if dryRun then w else w.updateBackupInfo world.now
  return (w, op, w.savedBatch? op dryRun)

/-- `inflate_begin`: inflate an IFA asset by `amounts`, each on a new output of the wallet. -/
def inflateBegin (w : Wallet) (world : World) (o : Online) (assetId : String) (amounts : List Nat)
    (feeRate : Nat := 1) (minConfirmations : Nat := 1) (dryRun : Bool := false) :
    Result (Wallet × InflateBeginResult) := do
  let (w, op, b) ← w.operationBegin world o dryRun fun w =>
    w.inflateBeginImpl assetId amounts feeRate minConfirmations dryRun
  return (w, { psbt := w.psbtOf op.tx, batchTransferIdx := b
               details := { fasciaPath := w.fasciaPath op.txid, minConfirmations
                            entropy := op.entropy } })

/-- `burn_begin`: burn an amount of an IFA or BFA asset, with an optional reason (hex). -/
def burnBegin (w : Wallet) (world : World) (o : Online) (assetId : String) (amount : Nat)
    (reason : Option String := none) (feeRate : Nat := 1) (minConfirmations : Nat := 1)
    (dryRun : Bool := false) : Result (Wallet × BurnBeginResult) := do
  let (w, op, b) ← w.operationBegin world o dryRun fun w =>
    w.burnBeginImpl assetId amount reason feeRate minConfirmations dryRun
  let burnReason := match op.main with
    | .burn _ (some r) => some (Hex.ofBytes r)
    | _ => none
  return (w, { psbt := w.psbtOf op.tx, batchTransferIdx := b
               details := { fasciaPath := w.fasciaPath op.txid, minConfirmations
                            entropy := op.entropy, burnReason } })

/-- `link_begin`: link an IFA or BFA asset to another contract, spending its link right. -/
def linkBegin (w : Wallet) (world : World) (o : Online) (assetId linkedTo : String)
    (skipContractChecks : Bool := false) (feeRate : Nat := 1) (minConfirmations : Nat := 1)
    (dryRun : Bool := false) : Result (Wallet × LinkBeginResult) := do
  let (w, op, b) ← w.operationBegin world o dryRun fun w =>
    w.linkBeginImpl assetId linkedTo skipContractChecks feeRate minConfirmations dryRun
  return (w, { psbt := w.psbtOf op.tx, batchTransferIdx := b
               details := { fasciaPath := w.fasciaPath op.txid, minConfirmations
                            entropy := op.entropy } })

/-- `inflate_end_impl` and `end_without_recipient_impl` as a step on the signed PSBT: rgb-lib's
end checks in order (the signed transaction extracted before the operation is looked up), then
the save, the broadcast of the signed transaction and the asset row; only a burn or a link has a
consignment, which embeds the signed transaction. -/
def operationEndStep (w : Wallet) (p : Psbt) (kind : TypeOfTransition) :
    Net (Wallet × OperationResult) := do
  let txid := p.tx.txid
  if let some b := w.db.batchByTxid? txid false then
    if b.status != .initiated then throw (.cannotEndTransfer (toString txid))
  let signed ← Net.ofResult (extractSigned p)
  let some op := w.pending.find? (·.txid == txid) | throw (.unknownTransfer (toString txid))
  if op.kind != kind then throw (.wrongOperation (toString txid))
  let some fascia := op.fascia | throw (.internal "missing fascia")
  let fascia := if kind == .burn || kind == .link then fascia.updateWitnessTx signed else fascia
  let spv := w.spvResolver (← get)
  let mut stock := w.stock
  let mut cons : List (String × Consignment) := []
  if kind == .burn || kind == .link then
    for (assetId, _) in op.recipients do
      let some cid := w.contractIdOf? assetId | throw (.assetNotFound assetId)
      -- `requested_opids`: the burn or link transitions of the asset's bundle
      let opids := ((fascia.bundles.find? cid).map fun b =>
        (b.knownTransitions.filter (·.transition.transitionType == kind.transitionType)).map
          (·.opid)).getD []
      let (c, proofs) ← Net.ofResult ((stock.transferFromFascia cid [] [] opids fascia
        (some spv)).mapError stockError)
      stock := stock.storeSpvProofs proofs
      cons := cons ++ [(assetId, c)]
  if !cons.isEmpty then w.modifyFiles (·.writeSent txid cons)
  let hashes := cons.map fun (a, c) => (a, (ProxyCrypto.Payload.consignment c).hash)
  let now ← Net.now
  let w : Wallet :=
    { w with stock, pending := w.pending.map fun p => if p.txid == txid then op else p }
  let w := w.updateOrSaveTransfers op .waitingConfirmations hashes now (syncUsed := false)
  let some b := w.db.batchByTxid? txid false | throw (.internal "missing batch transfer")
  let w ← w.broadcastSigned b.idx signed (some fascia)
  -- what the operation changes on its asset's row
  let upd (assetId : String) (lrs : List LocalRecipient) (a : DbAsset) : DbAsset :=
    if a.id != assetId then a else match op.main with
      | .inflate =>
        let known := a.knownCirculatingSupply.getD a.initialSupply
        { a with knownCirculatingSupply := some (known + (lrs.map (·.assignment.mainAmount)).sum) }
      | .link linkedTo => { a with linkedToContract := some linkedTo }
      | _ => a
  let assets := op.recipients.foldl (fun l (id, lrs) => l.map (upd id lrs)) w.db.assets
  return ({ w with db := { w.db with assets } }, ⟨txid, b.idx, op.entropy⟩)

/-- An end as an API call: online, the PSBT read, then `operationEndStep`; a backup misses
it. -/
def operationEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt)
    (kind : TypeOfTransition) : Result (Wallet × World × OperationResult) := do
  w.checkOnline o
  let p ← readPsbt psbt
  let (r, world') := (w.operationEndStep p kind).exec world
  let (w, res) ← r
  return (w.updateBackupInfo world.now, world', res)

/-- `inflate_end`. -/
def inflateEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × OperationResult) := w.operationEnd world o psbt .inflate

/-- `burn_end`. -/
def burnEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × OperationResult) := w.operationEnd world o psbt .burn

/-- `link_end`. -/
def linkEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × OperationResult) := w.operationEnd world o psbt .link

/-- An all-in-one operation: a wallet that can sign, online; a dry-run begin, signed, then the
end. -/
def runOperation (w : Wallet) (world : World) (o : Online) (kind : TypeOfTransition)
    (impl : Wallet → Net (Wallet × PendingOp)) :
    Result (Wallet × World × OperationResult) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  let (w, op) ← ((impl w).exec world).1
  let p ← w.signAll (w.psbtOf op.tx)
  let (r, world') := (w.operationEndStep p kind).exec world
  let (w, res) ← r
  return (w.updateBackupInfo world.now, world', res)

/-- `inflate`: issue more of an IFA asset by spending inflation rights. -/
def inflate (w : Wallet) (world : World) (o : Online) (assetId : String) (amounts : List Nat)
    (feeRate : Nat := 1) (minConfirmations : Nat := 1) :
    Result (Wallet × World × OperationResult) :=
  w.runOperation world o .inflate fun w =>
    w.inflateBeginImpl assetId amounts feeRate minConfirmations true

/-- `burn`: destroy an amount of an IFA or BFA asset, with an optional 32-byte reason (hex). -/
def burn (w : Wallet) (world : World) (o : Online) (assetId : String) (amount : Nat)
    (reason : Option String := none) (feeRate : Nat := 1) (minConfirmations : Nat := 1) :
    Result (Wallet × World × OperationResult) :=
  w.runOperation world o .burn fun w =>
    w.burnBeginImpl assetId amount reason feeRate minConfirmations true

/-- `link`: spend the link right of an IFA or BFA asset, recording the linked contract. -/
def link (w : Wallet) (world : World) (o : Online) (assetId linkedTo : String)
    (skipContractChecks : Bool := false) (feeRate : Nat := 1) (minConfirmations : Nat := 1) :
    Result (Wallet × World × OperationResult) :=
  w.runOperation world o .link fun w =>
    w.linkBeginImpl assetId linkedTo skipContractChecks feeRate minConfirmations true

end Wallet

end Rgb.Lib
