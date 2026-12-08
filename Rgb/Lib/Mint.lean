import Rgb.Lib.Operations

/-!
# Mints

A BFA asset is minted against a lock on its bridge, an EVM contract the genesis names. The
lock holds the minted amount under a lock id that commits to the mint operation and to its
witness transaction, and it must be included before a bridge block the mint commits to.

1. `mint_begin` (the minter) checks the operation in rgb-lib's order, then prepares the witness
   transaction: the mint transition spends one mint right (not assigned again), assigns the
   amount to the recipient's seal, records it as `issuedSupply` and commits to `beforeBlock`;
   the other state on the spent UTXOs moves to change. The transfer is saved as initiated, and
   the consignment is posted to the recipient's proxy before the transaction is signed. The
   operation is not registered on the sender proxy: the recipient does not ACK a mint.
2. The recipient's `refresh` checks the mint and saves what has to be locked
   (`get_received_mint`); its consignment then waits for the lock.
3. Someone makes the lock on the bridge. Once the bridge records it as of a finalized block,
   `mint_end` broadcasts and the recipient accepts the mint; both settle with confirmations.

A lock not included before its block expires the mint: `mint_end` fails it, as does
`fail_transfers`, and the recipient refuses it. `beforeBlock` must lie from the chain's
`min_mint_lock_blocks` to its `max_mint_lock_blocks` blocks after its latest block, leaving a
block for the lock.
-/

namespace Rgb.Lib

namespace Wallet

/-- `mint_begin` as a step: mint `recipient`'s amount of a BFA asset, the lock included before
bridge block `beforeBlock`. Checks in rgb-lib's order; the consignment is written, then posted
before signing: when the post fails, the file and what the recipient's proxy took stay in the
world the step leaves. -/
def mintBeginStep (w : Wallet) (assetId : String) (recipient : Recipient)
    (beforeBlock feeRate minConfirmations : Nat) (senderEndpoint : String) :
    Net (Wallet × MintBeginResult) := do
  let world ← get
  let now := world.now
  let a ← w.asset? assetId
  w.checkSchemaSupport a.schema
  if !a.schema.supportsMint then throw (.unsupportedMint a.schema)
  if !recipient.assignment.isFungible then throw .invalidAssignment
  let (opKey, w) := w.newOperationKey now
  checkFeeRate feeRate
  -- the wallet keeps a mint right to mint again
  let cands := w.inputUnspents (some now)
  let rights := (cands.flatMap (·.2)).filter fun al =>
    al.assetId == some assetId && al.status == .settled && al.assignment == .mintRight
  if rights.length == 1 then throw .lastMintRight
  let (spend, _) ← selectInputs assetId { mint := 1 } cands {} (maxInputAllocations .mint)
  -- a mint recipient is always a proxy one
  if recipient.transportEndpoints.isEmpty then
    throw (.invalidTransportEndpoints "no valid transport endpoints")
  let lr ← w.parseRecipient now a.schema recipient 1 0 opKey (mint := true)
  let lr := lr.markUsable (usableEndpoints world [lr])
  checkUsableEndpoints [lr]
  -- the latest block of the bridge's chain, through the endpoint checked to be on it
  let some cid := w.contractIdOf? assetId | throw (.assetNotFound assetId)
  let some g := w.stock.genesis? cid | throw (.assetNotFound assetId)
  let bridge ← match NoWallet.bridgeLocation g with
    | .ok (.evm b) => pure b
    | .error e => throw (.internal e)
  let chainId := bridge.chainId.toNat
  let some url := w.evmRpcUrls.lookup chainId | throw (.noEvmRpcUrl chainId)
  let some chain := w.evmChains.lookup chainId | throw (.noEvmRpcUrl chainId)
  let latest ← (← world.evmNet url).blockNumber
  Evm.checkMintBeforeBlock beforeBlock latest chain
  let witnessOuts : List TxOut := match lr.beneficiary with
    | .witnessVout s => [⟨lr.amountSat.toUInt64, s⟩]
    | .blindedSeal _ => []
  let (w, op) ← w.prepareOperation assetId spend { mint := 1 } (.mint beforeBlock) [lr]
    witnessOuts feeRate minConfirmations (some senderEndpoint) (some opKey)
  -- the consignment, posted to the recipient's proxy before the transaction is signed
  let some fascia := op.fascia | throw (.internal "missing fascia")
  let (outs, secrets) := match lr.beneficiary, lr.vout with
    | .blindedSeal s, _ => ([], [s])
    | .witnessVout _, some v => ([op.tx.outpoint v], [])
    | .witnessVout _, none => ([], [])
  let (c, proofs) ← (w.stock.transferFromFascia cid outs secrets [] fascia
    (some (w.spvResolver (← get)))).mapError stockError
  let w := { w with stock := w.stock.storeSpvProofs proofs }
  let hash := (ProxyCrypto.Payload.consignment c).hash
  modify fun world => world.setFiles w.walletDir
    ((world.filesOf w.walletDir).writeSent op.txid [(assetId, c)])
  -- the media of the contract terms only
  let medias := ((w.db.asset? assetId).map (w.assetMedias · none)).getD []
  discard <| postTransferData [lr] c medias opKey (some senderEndpoint) hash false
  let some b := w.db.batchByTxid? op.txid false | throw (.internal "missing batch transfer")
  let some opid := mintOpid? fascia cid | throw (.internal "mint transition missing from fascia")
  let info := { w.db.backupInfo with lastOperationTimestamp := now }
  let w := { w with pending := w.pending.map fun p => if p.txid == op.txid then op else p
                    db := { w.db with backupInfo := info } }
  return (w, { psbt := w.psbtOf op.tx, batchTransferIdx := b.idx
               details := { fasciaPath := w.fasciaPath op.txid, minConfirmations
                            entropy := op.entropy, opid } })

/-- `mint_begin`: online, then `mintBeginStep`. -/
def mintBegin (w : Wallet) (world : World) (o : Online) (assetId : String) (recipient : Recipient)
    (beforeBlock feeRate minConfirmations : Nat) (senderEndpoint : String) :
    Result (Wallet × World × MintBeginResult) := do
  w.checkOnline o
  let (r, world) := (w.mintBeginStep assetId recipient beforeBlock feeRate minConfirmations
    senderEndpoint).exec world
  let (w, res) ← r
  return (w, world, res)

/-- `mint_end` as a step on the signed PSBT: an initiated mint whose lock the bridge records as
of a finalized block, included in time, has its signed transaction broadcast with the fascia of
its begin; the known circulating supply becomes the bridge's, then the consignment files the
begin wrote are hashed. A mint that ended or failed cannot end again. -/
def mintEndStep (w : Wallet) (p : Psbt) : Net (Wallet × OperationResult) := do
  let txid := p.tx.txid
  if let some b := w.db.batchByTxid? txid false then
    if b.status != .initiated then throw (.cannotEndTransfer (toString txid))
  let signed ← Net.ofResult (extractSigned p)
  let some op := w.pending.find? (·.txid == txid) | throw (.unknownTransfer (toString txid))
  if op.kind != .mint then throw (.wrongOperation (toString txid))
  let world ← get
  let m ← Net.ofResult (w.sentMint op)
  let node ← Net.ofResult (Evm.checkMintLock world.evmNet w.evmRpcUrls m)
  -- the bridge accounts the minted amount too
  let supply := match m.bridgeLocation with
    | .evm c => Evm.readCirculatingSupply node c.address
  let w := w.setKnownSupply (toString m.contractId) supply
  -- the hashes of the consignment files the begin wrote (a missing one is an `io` error); the
  -- `used` flags of its endpoints are not written
  let files ← w.files
  let hashes ← Net.ofResult (op.recipients.mapM fun (a, _) =>
    match files.sentConsignmentAt? a txid with
    | some c => .ok (a, (ProxyCrypto.Payload.consignment c).hash)
    | none => .error (.io Backup.notFound))
  let w := w.updateOrSaveTransfers op .waitingConfirmations hashes world.now (syncUsed := false)
  let some b := w.db.batchByTxid? txid false | throw (.internal "missing batch transfer")
  let w ← w.broadcastSigned b.idx signed op.fascia
  let info := { w.db.backupInfo with lastOperationTimestamp := world.now }
  return ({ w with db := { w.db with backupInfo := info } }, ⟨txid, b.idx, op.entropy⟩)

/-- `mint_end`: online, the PSBT read, then `mintEndStep`. A lock not confirmed yet gives
`mintLockNotFound` and leaves the mint initiated; one that expired fails the mint, releasing its
inputs, and gives `mintLockExpired`. -/
def mintEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Wallet × World × Result OperationResult :=
  match w.checkOnline o *> readPsbt psbt with
  | .error e => (w, world, .error e)
  | .ok p =>
    let txid := p.tx.txid
    match (w.mintEndStep p).exec world with
    | (.ok (w', r), world') => (w', world', .ok r)
    | (.error (.mintLockExpired opid bb), world') =>
      let w' := match w.db.batchByTxid? txid false with
        | some b =>
          let f := w.failBatch world.now b.idx
          let info := { f.db.backupInfo with lastOperationTimestamp := world.now }
          { f with db := { f.db with backupInfo := info } }
        | none => w
      (w', world', .error (.mintLockExpired opid bb))
    | (.error e, world') => (w, world', .error e)

/-- `get_received_mint`: the mints this wallet checked that pay `recipientId`, of its incoming
transfers that did not fail, from their files in `world`: what each needs locked. -/
def getReceivedMint (w : Wallet) (world : World) (recipientId : String) :
    List Evm.ReceivedMint :=
  let files := world.filesOf w.walletDir
  w.db.transfers.filterMap fun t =>
    let receiving := (w.db.batchOfAssetTransfer? t.assetTransferIdx).any fun b =>
      b.incoming && b.status != .failed
    if t.recipientId == some recipientId && receiving then files.receivedMints.lookup t.idx
    else none

end Wallet

end Rgb.Lib
