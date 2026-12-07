import Rgb.Lib.Refresh

/-!
# Contracts, fees and PSBTs

`import_contract` adds a contract the wallet holds no state of from a contract file (validated
with the wallet's network, refused when already known), `export_contract` writes the
genesis-only consignment of a known asset to a file in a directory, and
`provide_out_of_band_consignment` takes a transfer consignment file. `get_fee_estimation` reads the
indexer's estimate for a target in blocks, in sat/vB, as an exact rational where rgb-lib
computes an `f64`. In the model a PSBT is its unsigned transaction, which signing
and finalizing return.
-/

namespace Rgb.Lib

/-- What the wallet's indexer answers when asked for fee estimates. -/
inductive FeeEstimates where
  /-- Esplora: its map of targets in blocks to sat/vB. -/
  | esplora (estimates : List (Nat × Rat))
  /-- Electrum: BTC/kB for the target, `-1` when it has no estimate. -/
  | electrum (btcPerKb : Rat)
  /-- Bitcoin Core (`estimatesmartfee`): the rate in sat/kvB, if it has one. -/
  | bitcoind (satPerKvb : Option Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Wallet

/-- `import_contract` once its file loaded as a contract: the schema, its support, an asset not
known yet, the validation, then the import; a backup becomes required. -/
def importLoadedContract (w : Wallet) (now : Nat) (c : Consignment) : Result Wallet := do
  let some schema := AssetSchema.ofSchemaId? c.schemaId
    | throw (.unknownRgbSchema (toString c.schemaId))
  w.checkSchemaSupport schema
  let id := toString c.contractId
  if (w.db.asset? id).isSome then throw (.assetAlreadyKnown id)
  match c.validate false schema.rules .dumb { chainNet := w.chainNet } with
  | .error e => throw (.consignmentValidationFailed (reprStr e))
  | .ok _ => pure ()
  let (ai, db) := w.db.fresh
  let row := assetRowOf schema c.genesis now
  let stock ← (w.stock.consumeGenesis c.genesis).mapError fun e => .internal (reprStr e)
  let w := { w with db := { db with assets := db.assets ++ [{ row with idx := ai }] }, stock }
  return w.updateBackupInfo now

/-- `import_contract` of the file at `contractPath`: it must open as a regular file
(`invalidFilePath`), hold at most `maxContractSize` bytes (`fileTooLarge`) and load as a contract
(`invalidContract`, each with the path); then `importLoadedContract`. -/
def importContract (w : Wallet) (world : World) (contractPath : String) : Result Wallet := do
  let (f, size) ← match world.fs.get? contractPath with
    | none | some .dir => throw (.invalidFilePath contractPath)
    | some (.file t) => pure (none, t.utf8ByteSize)
    | some (.backup _ _) => pure (none, 0)
    | some (.rgb f size) => pure (some f, size)
  if size > maxContractSize then throw (.fileTooLarge contractPath maxContractSize)
  let some c := f.bind fun f => (f.loadConsignment false).toOption
    | throw (.invalidContract contractPath)
  w.importLoadedContract world.now c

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
must load as a transfer consignment (`invalidFilePath` for a missing file, bytes that do not
decode or a contract), before any receive is matched; then `provideOutOfBandConsignment`. -/
def provideOutOfBandConsignmentFile (w : Wallet) (world : World) (o : Online)
    (consignmentPath : String) : Result (Wallet × World × List (Nat × RefreshedTransfer)) := do
  w.checkOnline o
  let some c := (match world.fs.get? consignmentPath with
      | some (.rgb f _) => (f.loadConsignment true).toOption
      | _ => none) | throw (.invalidFilePath consignmentPath)
  w.provideOutOfBandConsignment world o c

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

/-- `get_fee_estimation`: online, then `feeEstimation` of what the indexer answers. -/
def getFeeEstimation (w : Wallet) (o : Online) (fees : FeeEstimates) (blocks : Nat) :
    Result Rat := do
  w.checkOnline o
  feeEstimation fees blocks

/-- Sign a PSBT (`sign_psbt`); a watch-only wallet returns it unsigned. -/
def signPsbt (_w : Wallet) (tx : Tx) : Result Tx := .ok tx

/-- Finalize a PSBT (`finalize_psbt`). BDK refuses an input it cannot satisfy (one without its
signatures); transactions carry no witnesses in the model, so that refusal is not modelled. -/
def finalizePsbt (tx : Tx) : Result Tx := .ok tx

end Wallet

end Rgb.Lib
