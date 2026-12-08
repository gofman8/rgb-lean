import Rgb.Lib.Operations

/-!
# The Rust-only API

The methods rgb-lib exposes to Rust only (`rust_only.rs`), which RGB Lightning nodes use to
color the transactions they build themselves and to keep off-chain transfers: `color_psbt`
commits one transition per contract to a PSBT made elsewhere, with the amounts of an output map,
static blindings and a nonce; `color_psbt_and_consume` also consumes the fascia and composes the
consignments; a counterparty takes a consignment with `accept_transfer_consignment`; the stash's
witness statuses are set by hand (`upsert_witness`, `ignored` for off-chain transactions) or
re-resolved (`update_witnesses`); an operation of `send_begin` gets its consignments
(`create_consignments`) and a donation its end without proxies (`send_end_db_update_only`).
A txid text is 8 hex digits, found by its text in the consignment or the indexer's chain; the
random draws of rgb-lib (MPC entropy, seal blindings) come from an `entropy` argument.
-/

namespace Rgb.Lib.RustOnly

open Rgb

/-- RGB information to color one asset's outputs (`AssetColoringInfo`): the amount each vout
takes, and the blinding of their seals. -/
structure AssetColoringInfo where
  outputMap : OrdMap UInt32 UInt64
  staticBlinding : Option UInt64 := none
  deriving Repr, Inhabited

/-- RGB information to color a transaction (`ColoringInfo`): per contract its outputs, the MPC
entropy (`staticBlinding`) and the nonce of every transition, which orders off-chain ones. -/
structure ColoringInfo where
  assetInfoMap : OrdMap ContractId AssetColoringInfo
  staticBlinding : Option UInt64 := none
  nonce : Option UInt64 := none
  deriving Repr, Inhabited

/-- The seals each contract's transition assigns to, by contract (`AssetBeneficiariesMap`). -/
abbrev AssetBeneficiariesMap := List (ContractId × List (BuilderSeal GraphSeal))

/-- What `update_witnesses` reports (`UpdateRes`): witnesses resolved, failures with their text. -/
structure UpdateRes where
  succeeded : Nat
  failed : List (Txid × String)
  deriving DecidableEq, Repr, Inhabited

/-- `check_proxy_url`: `check_proxy` of the proxy at `url`, its information dropped. -/
def checkProxyUrl (world : World) (url : String) : Result Unit :=
  (ProxyClient.checkProxyIn world url).map fun _ => ()

/-- `strict_deserialize_from_file`'s text of an I/O error on a directory. -/
def isADirectory : String := "Is a directory (os error 21)"

/-- Model text of a file that does not decode as a fascia. -/
def notAFascia : String := "the data do not decode as a fascia"

/-- The text of `io::ErrorKind::InvalidInput`, a confined reader's error past its limit. -/
def invalidInput : String := "invalid input parameter"

/-- `load_fascia` (`read_fascia`): the file must be exactly one fascia, read within
`FASCIA_MAX_LEN` bytes, every failure `internal` with its path. -/
def loadFascia (path : String) (f : NoWallet.FasciaFile) : Result Fascia :=
  let err (e : String) : Result Fascia := .error (.internal s!"cannot read fascia {path}: {e}")
  match f with
  | .missing => err Backup.notFound
  | .notRegular => err isADirectory
  | .file _ none _ => err notAFascia
  | .file _ (some fa) trailing =>
    if NoWallet.fasciaStrictLen fa > NoWallet.fasciaMaxLen then err invalidInput
    else if trailing then err ContainerFile.notEntirelyConsumed else .ok fa

/-- `Psbt::from_unsigned_tx(..).unwrap()` of a transaction with witnesses. -/
def unsignedTxHasWitnesses : String :=
  "called `Result::unwrap()` on an `Err` value: UnsignedTxHasScriptWitnesses"

/-- The panic of `Option::unwrap` on `None`. -/
def unwrapNone : String := "called `Option::unwrap()` on a `None` value"

/-- `database` text of an asset row repeating a known asset id (the `asset.id` unique index). -/
def assetIdTaken : String :=
  "Execution Error: error returned from database: (code: 2067) UNIQUE constraint failed: asset.id"

/-- `Assignment::from_typed_assigns`: the assignment of a state of type `ty`, none for a type the
supported schemas do not define with that kind of state. -/
def fromTypedAssigns (ty : AssignmentType) : AllocatedState → Option Assignment
  | .amount v =>
    if ty == Schemas.osAsset then some (.fungible v)
    else if ty == Schemas.osInflation then some (.inflationRight v) else none
  | .data _ => if ty == Schemas.osAsset then some .nonFungible else none
  | .void =>
    if ty == Schemas.osLink then some .linkRight
    else if ty == Schemas.osMint then some .mintRight else none

/-- `extract_received_assignments` at `WitnessVout(vout)`: in the first bundle of the witness with
txid text `t`, every assignment whose revealed seal is on that vout of the witness transaction,
whatever its blinding. -/
def receivedAssignments (c : Consignment) (t : String) (vout : UInt32) :
    List (Opout × Assignment) :=
  match c.bundles.find? (toString ·.witnessId == t) with
  | none => []
  | some wb => wb.bundle.knownTransitions.flatMap fun kt =>
    kt.transition.assignments.toList.flatMap fun (ty, ta) =>
      ta.items.zipIdx.filterMap fun ((bs, st), no) =>
        if bs.revealed?.any fun g => g.txptr == .witnessTx && g.vout == vout then
          (fromTypedAssigns ty (AllocatedState.ofRevealed st)).map (⟨kt.opid, ty, no.toUInt16⟩, ·)
        else none

/-- The witness of txid text `t` among the bundles of `c`. -/
def witnessOf? (c : Consignment) (t : String) : Option Txid :=
  (c.bundles.find? (toString ·.witnessId == t)).map (·.witnessId)

/-- The wallet's blockchain resolver (`blockchain_resolver`): the session indexer's chain; every
question fails with the client's text when the indexer does not answer. A wallet that is not
online has none (rgb-lib unwraps it after `check_online`). -/
def blockchainResolver (w : Wallet) (world : World) : Resolver :=
  let failing (m : String) : Resolver :=
    { resolveWitness := fun t => .error (.resolverIssue (some t) m)
      getBlockHeader := fun _ => .error (.resolverIssue none m)
      checkChainNet := fun _ => .error (.resolverIssue none m) }
  match w.indexer.map world.indexerNet.reach with
  | some (.ok ix) => ix.chain.resolver w.chainNet
  | some (.error m) => failing m
  | none => failing unwrapNone

/-! ## Coloring -/

/-- A PSBT a call colors in place (`&mut Psbt`): its bitcoin data and the RGB data it carries
(proprietary keys, which `Psbt` does not keep); what the call did stays when it fails. -/
abbrev ColorM := ExceptT Error (StateM (Psbt × Option RgbPsbt))

/-- `color_psbt` as a step on the caller's PSBT and its RGB data: the PSBT extracted (a missing
input value is fine); an `OP_RETURN` added when there is none, first when an output is taproot,
else last, the PSBT made again from its transaction (input data and RGB data dropped). Per
contract, in id order, the `transfer` transition spends the visible allocations of the contract on
the inputs and assigns each vout its amount (zero skipped), the vouts shifted by one when an
output is taproot, with `InvalidColoringInfo` in rgb-lib's order; then the first `OP_RETURN`
hosts the opret commitment, with the static blinding as MPC entropy, the transitions pushed, the
close method and the unmodifiable flag set, the commitment made and the RGB data stripped. Each
change to the PSBT stays when a later step fails. Without static blindings, `entropy` is the MPC
entropy and the k-th seal's blinding `entropy + 1 + k`. -/
def colorPsbtStep (w : Wallet) (info : ColoringInfo) (entropy : UInt64 := 0) :
    ColorM (Fascia × AssetBeneficiariesMap) := do
  let (psbt, _) ← get
  let tx ← match psbt.extractTx with
    | .ok tx => pure tx
    | .error .missingInputValue => pure (psbt.tx.withWitness (psbt.inputs.map (·.finalWitness)))
    | .error _ => extractSigned psbt
  let opreturnFirst := tx.outputs.any (·.script.isTaproot)
  if !tx.outputs.any (·.script.isOpReturn) then
    let opret : TxOut := ⟨0, .opReturn none⟩
    let outputs := if opreturnFirst then opret :: tx.outputs else tx.outputs ++ [opret]
    if !tx.witness.isEmpty then throw (.internal unsignedTxHasWitnesses)
    let made : Psbt := { tx := { tx with outputs }, inputs := tx.inputs.map fun _ => {} }
    set (made, (none : Option RgbPsbt))
  let (psbt, carried) ← get
  let prevouts := psbt.tx.inputs.map (·.prevout)
  let mut transitions : List Transition := []
  let mut beneficiaries : AssetBeneficiariesMap := []
  let mut draws : Nat := 0
  for (cid, ai) in info.assetInfoMap.toList do
    let some schema := (w.stock.genesis? cid).bind (AssetSchema.ofSchemaId? ·.schemaId)
      | throw (.assetNotFound (toString cid))
    let mut b ← Wallet.built (w.stock.transitionBuilder cid "transfer")
    let mut available : Nat := 0
    let mut udaState : Option RevealedData := none
    for (_, op, st) in w.stock.allocationsAt cid prevouts do
      match st with
      | .amount v =>
        available := available + v.toNat
        if available > Bound.u64 then
          throw (.invalidColoringInfo "total asset amount in inputs exceeds u64::MAX")
      | .data d =>
        available := 1
        udaState := some d
      | .void => pure ()
      b ← Wallet.built (b.addInput op st)
    let mut seals : List (BuilderSeal GraphSeal) := []
    let mut sending : Nat := 0
    for (vout, amount) in ai.outputMap.toList do
      if amount == 0 then continue
      let v := if opreturnFirst then vout.toNat + 1 else vout.toNat
      if v > Bound.u32 then throw (.invalidColoringInfo "vout in output_map is too large")
      sending := sending + amount.toNat
      if sending > Bound.u64 then
        throw (.invalidColoringInfo "total amount in output_map exceeds u64::MAX")
      if v > psbt.tx.outputs.length then
        throw (.invalidColoringInfo "invalid vout in output_map, does not exist in the given PSBT")
      let blinding := ai.staticBlinding.getD (entropy + 1 + draws.toUInt64)
      if ai.staticBlinding.isNone then draws := draws + 1
      let bs : BuilderSeal GraphSeal := .revealed (GraphSeal.witnessVout v.toUInt32 blinding)
      seals := seals ++ [bs]
      if schema == .uda then
        let some d := udaState | throw (.internal unwrapNone)
        let ty ← Wallet.built (b.builder.assignmentType "assetOwner")
        b ← Wallet.built (b.addDataRaw ty bs d)
      else b ← Wallet.built (b.addFungibleState "assetOwner" bs amount)
    if sending > available then
      throw (.invalidColoringInfo
        s!"total amount in output_map ({sending}) greater than available ({available})")
    if let some n := info.nonce then b := b.setNonce n
    transitions := transitions ++ [← Wallet.built b.completeTransition]
    beneficiaries := beneficiaries ++ [(cid, seals)]
  let rgbPsbtError (m : String) : Error := .internal s!"RGB PSBT error: {m}"
  -- the caller's PSBT with the RGB data `rp`, whose transaction it takes
  let keep (rp : RgbPsbt) : ColorM Unit := set ({ psbt with tx := rp.tx }, some rp)
  let host := (psbt.tx.outputs.findIdx? (·.script.isOpReturn)).getD 0
  let base : RgbPsbt := match carried with
    | some r => { r with tx := psbt.tx }
    | none => { tx := psbt.tx }
  let mut rp : RgbPsbt := base.updateOutput host (·.setOpretHost.1)
  keep rp
  if let some e := info.staticBlinding then
    match rp.setMpcEntropy host e with
    | .ok (q, _) =>
      rp := q
      keep rp
    | .error err => throw (rgbPsbtError err.message)
  for t in transitions do
    match rp.pushTransition t with
    | .ok (q, _) =>
      rp := q
      keep rp
    | .error err => throw (rgbPsbtError err.message)
  rp := (rp.setRgbCloseMethod .opretFirst).setAsUnmodifiable
  keep rp
  let (r, q) := rp.commitState entropy
  keep q
  match r with
  | .ok fascia =>
    -- the RGB data stripped
    let colored := { psbt with tx := q.tx }
    set (colored, (none : Option RgbPsbt))
    checkPsbtParsable colored true
    return (fascia, beneficiaries)
  | .error e => throw (.internal s!"Error creating RGB commitment: {e.message}")

/-- `color_psbt` (`colorPsbtStep`) of `psbt` carrying the RGB data `rgbData`: the committed PSBT,
its RGB data stripped, the fascia and each contract's seals. -/
def colorPsbt (w : Wallet) (psbt : Psbt) (info : ColoringInfo) (entropy : UInt64 := 0)
    (rgbData : Option RgbPsbt := none) : Result (Psbt × Fascia × AssetBeneficiariesMap) :=
  match ((colorPsbtStep w info entropy).run).run (psbt, rgbData) with
  | (.ok (f, b), (p, _)) => .ok (p, f, b)
  | (.error e, _) => .error e

/-- `color_psbt_and_consume` as a step on the caller's PSBT: `colorPsbtStep`, the fascia
consumed as tentative, then per contract the transfer consignment of its seals on the witness,
under that witness, with the SPV proofs the session's indexer gives, which the stash keeps. -/
def colorPsbtAndConsumeStep (w : Wallet) (world : World) (info : ColoringInfo)
    (entropy : UInt64 := 0) : ColorM (Wallet × List Consignment) := do
  let (fascia, beneficiaries) ← colorPsbtStep w info entropy
  let txid := (← get).1.tx.txid
  let mut stock ← (w.stock.consumeFascia fascia .tentative).mapError Wallet.stockError
  let mut transfers : List Consignment := []
  for (cid, seals) in beneficiaries do
    let outs := seals.filterMap fun s => s.revealed?.map fun g => (⟨txid, g.vout⟩ : Outpoint)
    let secrets := seals.filterMap fun s => if s.isRevealed then none else some s.toSecret
    let (c, proofs) ← (stock.transfer cid outs secrets [] (some txid)
      (some (w.spvResolver world))).mapError Wallet.stockError
    stock := stock.storeSpvProofs proofs
    transfers := transfers ++ [c]
  return ({ w with stock }, transfers)

/-- `color_psbt_and_consume` (`colorPsbtAndConsumeStep`) of `psbt` carrying the RGB data
`rgbData`: the wallet, the colored PSBT and the consignments. -/
def colorPsbtAndConsume (w : Wallet) (world : World) (psbt : Psbt) (info : ColoringInfo)
    (entropy : UInt64 := 0) (rgbData : Option RgbPsbt := none) :
    Result (Wallet × Psbt × List Consignment) :=
  match ((colorPsbtAndConsumeStep w world info entropy).run).run (psbt, rgbData) with
  | (.ok (w, cs), (p, _)) => .ok (w, p, cs)
  | (.error e, _) => .error e

/-- `consume_fascia`: the fascia into the stash, its witness with the given status, tentative
when none. -/
def consumeFascia (w : Wallet) (f : Fascia) (o : Option WitnessOrd) : Result Wallet := do
  let stock ← (w.stock.consumeFascia f (o.getD .tentative)).mapError Wallet.stockError
  return { w with stock }

/-- `upsert_witness`: the status of a witness, known or not. -/
def upsertWitness (w : Wallet) (t : Txid) (o : WitnessOrd) : Wallet :=
  { w with stock := w.stock.upsertWitness t o }

/-- `update_witnesses`: online, then the stash's witnesses re-resolved with the session's indexer,
from `afterHeight` and with the stored ones of `force`. -/
def updateWitnesses (w : Wallet) (world : World) (o : Online) (afterHeight : Nat)
    (force : List Txid) : Result (Wallet × UpdateRes) := do
  w.checkOnline o
  let (stock, succeeded, failed) :=
    w.stock.updateWitnessesWith (blockchainResolver w world) afterHeight force
  return ({ w with stock }, ⟨succeeded, failed.map fun (t, e) => (t, e.message)⟩)

/-- `get_tx_height`: online, the txid text, then the session indexer's answer: the height of a
mined transaction, none for one unmined or unknown; a failing resolver is a `network` error. -/
def getTxHeight (w : Wallet) (world : World) (o : Online) (txid : String) :
    Result (Option Nat) := do
  w.checkOnline o
  let some t := NoWallet.idText? txid | throw .invalidTxid
  let ix ← match w.indexer.map world.indexerNet.reach with
    | some (.ok ix) => pure ix
    | some (.error m) => throw (.network (resolverIssueText (some t) m))
    | none => throw .offline
  let some tx := ix.chain.allTxs.find? (toString ·.txid == t) | return none
  match (ix.chain.resolver w.chainNet).resolveWitness tx.txid with
  | .error e => throw (.network e.message)
  | .ok (.resolved _ (.mined pos)) => return some pos.height
  | .ok _ => return none

/-! ## Receiving off-chain -/

/-- `accept_transfer_consignment` of the transfer consignment file at `path`, paying `vout` of the
witness with txid text `txid` with the seal `blinding`: online, the txid, the file, its schema
and its support; the seal stored; phase 1 and claims as for a received consignment
(`invalidConsignment`); the assignments of the first bundle of that witness on that vout; phase
2 with that witness from the consignment as tentative, then the reject list
(`consignmentRejected`); the contract and the transfer into the stash, no asset row. Returns the
consignment, the received assignments and the hex digests of the contract's media. -/
def acceptTransferConsignment (w : Wallet) (world : World) (o : Online) (path txid : String)
    (vout : UInt32) (blinding : UInt64) :
    Result (Wallet × Consignment × List Assignment × List String) := do
  w.checkOnline o
  let some t := NoWallet.idText? txid | throw .invalidTxid
  let some c := (match world.fs.get? path with
      | some (.rgb f _) => (f.loadConsignment true).toOption.bind fun c =>
        (UncheckedConsignment.mk c).intoChecked.toOption
      | _ => none) | throw (.invalidFilePath path)
  let some schema := AssetSchema.ofSchemaId? c.schemaId
    | throw (.unknownRgbSchema (toString c.schemaId))
  w.checkSchemaSupport schema
  let stock := w.stock.storeSecretSeal (GraphSeal.witnessVout vout blinding)
  let cfg : ValidationConfig := { chainNet := w.chainNet, buildOpsDag := schema.supportsRejectList }
  let p ← (NoWallet.validateWithClaims c true schema (.evm w.evmRpcUrls world.evmNet) cfg).mapError
    Wallet.receivedValidationError
  let received := receivedAssignments c t vout
  let r := NoWallet.offchainResolver c (witnessOf? c t) (blockchainResolver w world)
  let vc ← w.checkReceivedConsignment world p r schema (received.map (·.1)) true
  let digests := ((extractAttachments schema c.genesis).map (Hex.ofBytes ·.digest)).eraseDups
  let stock ← (stock.consumeConsignment vc r).mapError Wallet.stockError
  return ({ w with stock }, c, received.map (·.2), digests)

/-- `save_new_asset` of a transfer consignment whose witness `offchainTxid` comes from the
consignment: online, the txid, the schema, its full validation with the wallet's network (errors
as they are), then the contract into the stash (whose schema it must have imported: no check of
the wallet's supported schemas comes first) and the asset row (a known asset breaks the
`asset.id` unique index); an IFA's known circulating supply is what the consignment issued. -/
def saveNewAsset (w : Wallet) (world : World) (o : Online) (c : Consignment)
    (offchainTxid : String) : Result Wallet := do
  w.checkOnline o
  let some t := NoWallet.idText? offchainTxid | throw .invalidTxid
  let some schema := AssetSchema.ofSchemaId? c.schemaId
    | throw (.unknownRgbSchema (toString c.schemaId))
  let p ← NoWallet.validateWithClaims c true schema (.evm w.evmRpcUrls world.evmNet)
    { chainNet := w.chainNet }
  discard <| NoWallet.resolveWitnesses p
    (NoWallet.offchainResolver c (witnessOf? c t) (blockchainResolver w world))
  let w' ← w.saveNewAsset world.now schema c.genesis (some (Wallet.issuedSupplyOf c))
  if (w.db.asset? (toString c.contractId)).isSome then throw (.database assetIdTaken)
  return w'.updateBackupInfo world.now

/-! ## Wallet data -/

/-- `list_unspents_vanilla`: the vanilla keychain synced unless skipped (no online check then),
BDK's unspents of the vanilla keychain, and with `minConfirmations` those the session's indexer
knows with as many confirmations; offline that check panics (`indexer()` unwraps). -/
def listUnspentsVanilla (w : Wallet) (world : World) (o : Online) (minConfirmations : Nat)
    (skipSync : Bool) : Result (Wallet × List LocalOutput) := do
  let w ← w.syncIfRequested world (some o) skipSync .internal
  let unspents := w.localUnspents.filter (·.keychain == .internal)
  if minConfirmations == 0 then return (w, unspents)
  let mut kept : List LocalOutput := []
  for u in unspents do
    if w.indexer.isNone then throw (.internal unwrapNone)
    match (← w.indexerView world).txConfirmations u.outpoint.txid with
    | some n => if n ≥ minConfirmations then kept := kept ++ [u]
    | none => pure ()
  return (w, kept)

/-- `is_asset_known`: the database has the asset. -/
def isAssetKnown (w : Wallet) (cid : ContractId) : Bool := (w.db.asset? (toString cid)).isSome

/-- `list_asset_media`: a known asset (`assetNotFound`), its terms media and a UDA token's media
and attachments, each once. -/
def listAssetMedia (w : Wallet) (assetId : String) : Result (List Media) := do
  let a ← w.asset? assetId
  return w.assetMedias a (if a.schema == .uda then w.getAssetToken a.idx else none)

/-- `get_send_consignment_path`: the consignment of an asset in a transfer's directory. -/
def getSendConsignmentPath (w : Wallet) (assetId transferId : String) : String :=
  Backup.join (Backup.join (w.transferDir transferId) (assetId.replace assetIdPrefix ""))
    consignmentFile

/-! ## Operations of `send_begin` -/

/-- `get_transfer_end_data`: the PSBT's transaction extracted, then the operation of its txid
(`unknownTransfer`) and its fascia. -/
def transferEndData (w : Wallet) (p : Psbt) : Result (PendingOp × Fascia) := do
  let tx ← extractSigned p
  let some op := w.operation? tx.txid | throw (.unknownTransfer (toString tx.txid))
  let some fascia := op.fascia | throw (.internal "missing fascia")
  return (op, fascia)

/-- `gen_consignments`: per asset of the operation, the transfer of its recipients' seals from the
fascia (a burn's or a link's transitions requested), with the SPV proofs the session's indexer
gives, which the stash keeps. -/
def genConsignments (w : Wallet) (world : World) (op : PendingOp) (fascia : Fascia) :
    Result (Stock × List (String × Consignment)) := do
  let mut stock := w.stock
  let mut cons : List (String × Consignment) := []
  for (assetId, ls) in op.recipients do
    let some cid := w.contractIdOf? assetId | throw (.assetNotFound assetId)
    let secrets := ls.filterMap fun lr => match lr.beneficiary with
      | .blindedSeal s => some s
      | _ => none
    let outs := ls.filterMap fun lr => match lr.beneficiary, lr.vout with
      | .witnessVout _, some v => some (op.tx.outpoint v)
      | _, _ => none
    let opids := if op.kind == .burn || op.kind == .link then
        ((fascia.bundles.find? cid).map fun b =>
          (b.knownTransitions.filter (·.transition.transitionType == op.kind.transitionType)).map
            (·.opid)).getD []
      else []
    let (c, proofs) ← (stock.transferFromFascia cid outs secrets opids fascia
      (some (w.spvResolver world))).mapError Wallet.stockError
    stock := stock.storeSpvProofs proofs
    cons := cons ++ [(assetId, c)]
  return (stock, cons)

/-- `create_consignments` of a begin's PSBT: the PSBT read, the operation's end data, then its
consignments into its directory; no kind or donation check. -/
def createConsignments (w : Wallet) (world : World) (psbt : Except String Psbt) :
    Result (Wallet × World) := do
  let p ← readPsbt psbt
  let (op, fascia) ← transferEndData w p
  let (stock, cons) ← genConsignments w world op fascia
  let files := (world.filesOf w.walletDir).writeSent op.txid cons
  return ({ w with stock }, world.setFiles w.walletDir files)

/-- `send_end_db_update_only` as a step on the signed PSBT: an operation saved by a begin ends only
while initiated (`cannotEndTransfer`); its end data; a donation send only (`wrongOperation`);
the signed transaction broadcast and applied (no fascia consumed); the hashes of the consignments
`create_consignments` wrote (a missing one is an `io` error); then the transfers wait for
confirmations. -/
def sendEndDbUpdateOnlyStep (w : Wallet) (p : Psbt) : Net (Wallet × OperationResult) := do
  let txid := p.tx.txid
  if let some b := w.db.batchByTxid? txid false then
    if b.status != .initiated then throw (.cannotEndTransfer (toString txid))
  let (op, _) ← Net.ofResult (transferEndData w p)
  if op.kind != .transfer || !op.donation then throw (.wrongOperation (toString txid))
  let signed ← Net.ofResult (extractSigned p)
  broadcastTx w signed
  let now ← Net.now
  let w := w.afterBroadcast signed now
  let files ← w.files
  let hashes ← Net.ofResult (op.recipients.mapM fun (a, _) =>
    match files.sentConsignmentAt? a txid with
    | some c => .ok (a, (ProxyCrypto.Payload.consignment c).hash)
    | none => .error (.io Backup.notFound))
  let w := w.updateOrSaveTransfers op .waitingConfirmations hashes now
  let bi := ((w.db.batchByTxid? txid false).map (·.idx)).getD 0
  return (w.updateBackupInfo now, ⟨txid, bi, op.entropy⟩)

/-- `send_end_db_update_only`: online, the PSBT read, then `sendEndDbUpdateOnlyStep`. -/
def sendEndDbUpdateOnly (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × OperationResult) := do
  w.checkOnline o
  let p ← readPsbt psbt
  let (r, world) := (sendEndDbUpdateOnlyStep w p).run world
  let (w, res) ← r
  return (w, world, res)

end Rgb.Lib.RustOnly
