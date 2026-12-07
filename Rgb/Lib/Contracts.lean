import Rgb.Lib.Refresh

/-!
# Contracts, fees and PSBTs

`import_contract` adds a contract the wallet holds no state of from a contract file (validated
with the wallet's network, refused when already known), `export_contract` writes the
genesis-only consignment of a known asset to a file in a directory, and
`provide_out_of_band_consignment` takes a transfer consignment file. `get_fee_estimation` reads the
session's indexer's estimate for a target in blocks, in sat/vB, as an exact rational where rgb-lib
computes an `f64`. In the model a PSBT is its unsigned transaction, which signing
and finalizing return.
-/

namespace Rgb.Lib

open Backup (FsM)

namespace Wallet

/-- `import_contract` once its file loaded as a contract, on a file system: the schema, its
support, an asset not known yet, the validation, then the media the contract defines, from the
media directory or else from the files given (`saveProvidedAttachments`, `invalidAttachments`
when one is neither), then the import, whose failure removes the media saved; a backup becomes
required. -/
def importLoadedContract (w : Wallet) (now : Nat) (c : Consignment)
    (mediaFilePaths : List String := []) : FsM Wallet := do
  let schema ← FsM.ofResult do
    let some schema := AssetSchema.ofSchemaId? c.schemaId
      | throw (.unknownRgbSchema (toString c.schemaId))
    w.checkSchemaSupport schema
    let id := toString c.contractId
    if (w.db.asset? id).isSome then throw (.assetAlreadyKnown id)
    match c.validate false schema.rules .dumb { chainNet := w.chainNet } with
    | .error e => throw (.consignmentValidationFailed (reprStr e))
    | .ok _ => pure schema
  let some saved ← w.saveProvidedAttachments (extractAttachments schema c.genesis) mediaFilePaths
    | throw (.invalidAttachments "media defined by the contract was not provided")
  match w.saveNewAsset now schema c.genesis with
  | .ok w => return w.updateBackupInfo now
  | .error e => discardMediaFiles saved; throw e

/-- `import_contract` of the file at `contractPath`: it must open as a regular file
(`invalidFilePath`), hold at most `maxContractSize` bytes (`fileTooLarge`) and load as a contract
within the bounds of its types (`invalidContract`, each with the path); then
`importLoadedContract` with the media files given, on the world's file system, which the result
carries. -/
def importContract (w : Wallet) (world : World) (contractPath : String)
    (mediaFilePaths : List String := []) : Result (Wallet × World) := do
  let (f, size) ← match world.fs.get? contractPath with
    | none | some .dir => throw (.invalidFilePath contractPath)
    | some (.file t) => pure (none, t.utf8ByteSize)
    | some (.backup _ _) => pure (none, 0)
    | some (.rgb f size) => pure (some f, size)
  if size > maxContractSize then throw (.fileTooLarge contractPath maxContractSize)
  let some c := f.bind fun f => (f.loadConsignment false).toOption.bind
      (fun c => (UncheckedConsignment.mk c).intoChecked.toOption)
    | throw (.invalidContract contractPath)
  let (r, fs) := (w.importLoadedContract world.now c mediaFilePaths).exec world.fs
  return (← r, { world with fs })

/-- The genesis-only consignment of a known asset, which `export_contract` writes. -/
def contractConsignment (w : Wallet) (assetId : String) : Result Consignment := do
  let _ ← w.asset? assetId
  let some cid := w.contractIdOf? assetId | throw (.assetNotFound assetId)
  (w.stock.exportContract cid).mapError fun e => .internal (reprStr e)

/-- Size of a contract file in the model: the container's head and the genesis' encoding. -/
def contractFileSize (c : Consignment) : Nat := 7 + (encode c.genesis).length

/-- `export_contract`: a known asset, a directory `destinationDir` (`invalidFilePath`); the
contract goes to `<asset id without rgb:>.rgb` there, never over an existing file
(`fileAlreadyExists` with its path). Returns the world with the file and the file's path. -/
def exportContract (w : Wallet) (world : World) (assetId destinationDir : String) :
    Result (World × String) := do
  let _ ← w.asset? assetId
  if !world.fs.isDir destinationDir then throw (.invalidFilePath destinationDir)
  let path := Backup.join (Backup.norm destinationDir) (assetId.replace assetIdPrefix "" ++ ".rgb")
  let c ← w.contractConsignment assetId
  if world.fs.exists_ path then throw (.fileAlreadyExists path)
  let fs := world.fs.write path (.rgb (c.save false) (contractFileSize c))
  return ({ world with fs }, path)

/-- `provide_out_of_band_consignment` of the file at `consignmentPath`: online, then the file
must load as a transfer consignment within the bounds of its types (`invalidFilePath` for a
missing file, bytes that do not decode, a bound broken or a contract), before any receive is
matched; then `provideOutOfBandConsignment` with the media files given. -/
def provideOutOfBandConsignmentFile (w : Wallet) (world : World) (o : Online)
    (consignmentPath : String) (mediaFilePaths : List String := []) :
    Result (Wallet × World × List (Nat × RefreshedTransfer)) := do
  w.checkOnline o
  let some c := (match world.fs.get? consignmentPath with
      | some (.rgb f _) =>
        (f.loadConsignment true).toOption.bind fun c =>
          (UncheckedConsignment.mk c).intoChecked.toOption
      | _ => none) | throw (.invalidFilePath consignmentPath)
  w.provideOutOfBandConsignment world o c mediaFilePaths

/-- `inspect_fascia` of a wallet: the PSBT, then the fascia file; every PSBT input must carry the
output it spends and pay the wallet. Each bundle's inputs resolve from the allocations the stash
holds on the spent outputs, which the bundle must all spend; the asset's schema, from its
genesis, checks the assignment types. An output is the wallet's when the witness output it names
pays the wallet, the DB knows its UTXO, or the stash knows its concealed seal. -/
def inspectFascia (w : Wallet) (psbt : Except String Psbt) (path : String)
    (file : NoWallet.FasciaFile)
    (entropy : Option UInt64) (maxFasciaSize maxBundles : Nat) : Result NoWallet.RgbInspection := do
  let p ← psbt.mapError .invalidPsbt
  let f ← NoWallet.fasciaFromFile path file maxFasciaSize
  for i in p.inputs do
    let some u := i.witnessUtxo | throw (.rgbInspection "RGB-related PSBTs require segwit")
    if !w.isMine u.script then
      throw (.rgbInspection "found a PSBT input that does not belong to this wallet")
  let spent := p.tx.inputs.map (·.prevout)
  let isOurs (bs : BuilderSeal GraphSeal) : Option Bool := some <| match bs with
    | .revealed g => match g.txptr with
      | .witnessTx => (p.tx.outputAt? g.vout).any (w.isMine ·.script)
      | .txid t => (w.db.txo? ⟨t, g.vout⟩).isSome
    | .concealed secret => w.stock.secretSeals.any (·.1 == secret)
  NoWallet.fasciaInspection p.tx f entropy maxBundles fun cid bundle tx => do
    let stockInputs := (w.stock.allocationsAt cid spent).map fun (o, op, st) =>
      (op, (o, assignmentOf op st))
    let declared := bundle.knownTransitions.flatMap (·.transition.inputs.toList)
    let extra := (stockInputs.map (·.1)).filter (!declared.contains ·)
    if !extra.isEmpty then
      throw (.rgbInspection (s!"bundle for contract {cid}: stock contains {extra.length} " ++
        s!"input(s) not declared in bundle (malformed transfer?): {extra}"))
    let some g := w.stock.genesis? cid
      | throw (.internal (reprStr (StockError.inconsistency (.contractAbsent cid))))
    let some schema := AssetSchema.ofSchemaId? g.schemaId
      | throw (.unknownRgbSchema (toString g.schemaId))
    NoWallet.bundleInfo cid (some schema) g.chainNet bundle tx true true (stockInputs.lookup ·)
      (fun _ => none) isOurs

/-- Fee estimate in sat/vB for confirmation within `blocks` (`get_fee_estimation_impl`): the rate
of Bitcoin Core or Electrum converted; from Esplora's map, an exact target or linear interpolation
between the nearest targets around it. -/
def feeEstimation (fees : FeeEstimates) (blocks : Nat) : Result Rat := do
  if blocks < minBlockEstimation || blocks > maxBlockEstimation then throw .invalidEstimationBlocks
  let estimates ← match fees with
    | .bitcoind none => throw .cannotEstimateFees
    | .bitcoind (some r) => return (r : Rat) / 1000
    | .electrum e => if e == -1 then throw .cannotEstimateFees else return e * 100000000 / 1000
    | .esplora estimates => pure estimates
  if estimates.isEmpty then throw .cannotEstimateFees
  match estimates.find? (·.1 == blocks) with
  | some (_, v) => return v
  | none =>
    let lower := (estimates.filter (·.1 < blocks)).foldl (fun (acc : Option (Nat × Rat)) e =>
      match acc with
      | some a => if e.1 > a.1 then some e else acc
      | none => some e) none
    let upper := (estimates.filter (·.1 > blocks)).foldl (fun (acc : Option (Nat × Rat)) e =>
      match acc with
      | some a => if e.1 < a.1 then some e else acc
      | none => some e) none
    match lower, upper with
    | some (x1, y1), some (x2, y2) =>
      let (b, x1, x2) : Rat × Rat × Rat := (blocks, x1, x2)
      return y1 + (b - x1) / (x2 - x1) * (y2 - y1)
    | _, _ => throw (.internal "esplora map doesn't contain the expected keys")

/-- `get_fee_estimation`: online, the target's bounds before any call, then `feeEstimation` of what
the session's indexer answers (`Error.indexer` when it does not answer). -/
def getFeeEstimation (w : Wallet) (world : World) (o : Online) (blocks : Nat) : Result Rat := do
  w.checkOnline o
  if blocks < minBlockEstimation || blocks > maxBlockEstimation then throw .invalidEstimationBlocks
  feeEstimation ((← w.indexerView world).feeEstimates blocks) blocks

/-- Sign a PSBT (`sign_psbt`); a watch-only wallet returns it unsigned. -/
def signPsbt (_w : Wallet) (tx : Tx) : Result Tx := .ok tx

/-- Finalize a PSBT (`finalize_psbt`). BDK refuses an input it cannot satisfy (one without its
signatures); transactions carry no witnesses in the model, so that refusal is not modelled. -/
def finalizePsbt (tx : Tx) : Result Tx := .ok tx

end Wallet

end Rgb.Lib
