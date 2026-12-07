import Rgb.Lib.Wallet

/-!
# Opening a wallet made by an older rgb-lib

The steps that bring an existing wallet directory up to this rgb-lib when a wallet opens it
(`wallet/core.rs` `setup_db`): the database migrations its `Migrator` has not recorded, applied
in order, and before the migration recording the `.rgb` extension of consignment files, the
renaming of the files saved without it.

The database is a snapshot of a wallet (`Lifecycle`): a migration changes the snapshot as the
SQL migration changes the tables. A table a migration creates is empty and a column it adds
takes its default in every row; the data changes follow.
-/

namespace Rgb.Lib.Upgrade

open Backup (Fs FsM join baseName parent?)

/-! ## Database migrations -/

/-- The migration recording that consignment files have the `.rgb` extension. -/
def consignmentExtension : String := "m20261124_120000_consignment_extension"

/-- sea-orm's text for a recorded migration rgb-lib does not have. -/
def missingMigration (v : String) : String :=
  s!"Migration file of version '{v}' is missing, " ++
    "this migration has been applied but its file is missing"

/-- `get_pending_migrations`: rgb-lib's migrations the database has not recorded, in order; a
recorded one rgb-lib does not have (a database of a newer rgb-lib) is sea-orm's error. -/
def pendingMigrations (d : Db) : Result (List String) := do
  let unknown := d.migrations.filter (!migrationNames.contains ·)
  if !unknown.isEmpty then
    throw (.database ("Custom Error: " ++ "\n".intercalate (unknown.map missingMigration)))
  return migrationNames.filter (!d.migrations.contains ·)

/-- `incoming_rework`: a batch transfer takes the `incoming` of the first transfer of its asset
transfers, `true` without one; the transfers lose theirs. -/
def incomingRework (d : Db) : Db :=
  let first (b : DbBatchTransfer) : Option Bool :=
    let ats := (d.assetTransfersOf b.idx).map (·.idx)
    (d.transfers.find? fun t => ats.contains t.assetTransferIdx).bind (·.incoming)
  let batches := d.batchTransfers.map fun b => { b with incoming := (first b).getD true }
  { d with batchTransfers := batches, transfers := d.transfers.map ({ · with incoming := none }) }

/-- `reserved_txo_colored`: a reservation keeps its wallet transaction as the vanilla one; one
reserved for nothing is dropped. -/
def reservedTxoColored (d : Db) : Db :=
  let kept := d.reserved.filter (·.forVanilla.isSome)
  { d with reserved := kept.map ({ · with forColored := none }) }

/-- `proxy_v1`: the columns of the proxy protocol take their defaults (recipient proxy endpoints,
no encryption), then each outgoing operation not ended, or ended and waiting for its
counterparty, fails at `now`: its transfer data predates the protocol. -/
def proxyV1 (now : Nat) (d : Db) : Db :=
  let transfer (t : DbTransfer) : DbTransfer :=
    { t with recipientPubkey := none, consignmentHash := none, recipientEncryption := .unsupported
             ackSignature := none, proxyTransferId := none, invoiceExpiration := none }
  let batch (b : DbBatchTransfer) : DbBatchTransfer :=
    let b := { b with operationSecretKey := none, broadcastDeadline := none
                      retentionDeadline := none }
    if !b.incoming && (b.status == .initiated || b.status == .waitingCounterparty) then
      { b with status := .failed, updatedAt := now }
    else b
  { d with transfers := d.transfers.map transfer, batchTransfers := d.batchTransfers.map batch
           endpoints := d.endpoints.map ({ · with kind := .recipientProxy }) }

/-- `asset_transfer_transition`: an asset transfer of an outgoing operation records a burn when a
transfer of it has no recipient, an inflation when it has issue colorings, a transfer otherwise;
the others record none. -/
def transitionBackfill (d : Db) : Db :=
  let kind (a : DbAssetTransfer) : Option TypeOfTransition :=
    if (d.batch? a.batchTransferIdx).any (!·.incoming) then
      if (d.transfersOf a.idx).any (·.recipientId.isNone) then some .burn
      else if (d.coloringsOf a.idx).any (·.type == .issue) then some .inflate
      else some .transfer
    else none
  { d with assetTransfers := d.assetTransfers.map fun a => { a with transitionType := kind a } }

/-- What migration `name` does to a stored wallet, at time `now`. -/
def applyMigration (now : Nat) (w : Wallet) (name : String) : Wallet :=
  let d := w.db
  let assets (f : DbAsset → DbAsset) : Wallet :=
    { w with db := { d with assets := d.assets.map f } }
  let transfers (f : DbTransfer → DbTransfer) : Wallet :=
    { w with db := { d with transfers := d.transfers.map f } }
  match name with
  | "m20251017_074408_asset_update" =>
    assets ({ · with maxSupply := none, knownCirculatingSupply := none })
  | "m20251105_132121_asset_update" => assets ({ · with rejectList := none })
  | "m20251215_124959_backup_info_update" =>
    let info := { d.backupInfo with lastProcessedOperationIdx := none }
    { w with db := { d with backupInfo := info } }
  | "m20260414_134758_add_reserved_txo" => { w with db := { d with reserved := [] } }
  | "m20260625_121819_incoming_rework" => { w with db := incomingRework d }
  | "m20260727_115821_add_bdk_tables" =>
    { w with db := { d with hasBdkChangeset := false }, coloredNext := 0, vanillaNext := 0
             bdk := {} }
  | "m20261020_111428_reserved_txo_colored" => { w with db := reservedTxoColored d }
  | "m20261020_141856_add_rgb_storage_tables" => { w with stock := {} }
  | "m20261020_142324_proxy_v1" => { w with db := proxyV1 now d }
  | "m20261020_142840_asset_transfer_transition" => { w with db := transitionBackfill d }
  | "m20261020_143313_asset_links" =>
    assets ({ · with linkedFromContract := none, linkedToContract := none })
  | "m20261117_160000_asset_bridge_location" => assets ({ · with bridgeLocation := none })
  | "m20261125_120000_invoice_reuse" =>
    let w := transfers ({ · with invoiceIdx := none, receiveDir := none })
    { w with db := { w.db with invoices := [] } }
  | "m20261126_120000_add_receive_amount_policy" =>
    transfers ({ · with receiveAmountPolicy := none })
  | _ => w

/-- `Migrator::up`: the pending migrations in order, each recorded once applied. -/
def migrate (now : Nat) (pending : List String) (w : Wallet) : Wallet :=
  pending.foldl (init := w) fun w m =>
    let w := applyMigration now w m
    { w with db := { w.db with migrations := w.db.migrations ++ [m] } }

/-! ## Legacy consignment file names -/

/-- `Path::extension` of a file name: what follows its last dot, unless that dot starts it. -/
def extension? (name : String) : Option String :=
  match (name.splitOn ".").reverse with
  | ext :: rest@(_ :: _) => if ".".intercalate rest.reverse == "" then none else some ext
  | _ => none

/-- `Path::with_extension`: the file name's extension replaced by `ext`. -/
def withExtension (path ext : String) : String :=
  let name := baseName path
  let stem := match extension? name with
    | some e => String.ofList (name.toList.take (name.length - e.length - 1))
    | none => name
  join ((parent? path).getD "") (stem ++ "." ++ ext)

/-- `subdirs`: the directories directly in `dir`, none when it is not a directory. -/
def subdirs (fs : Fs) (dir : String) : List String :=
  if fs.isDir dir then ((fs.children dir).map (join dir)).filter fs.isDir else []

/-- `rename_files`: each file directly in `dir` that `newPath` gives a path is renamed; a
directory at that path is the error of `rename`. -/
def renameFiles (dir : String) (newPath : String → Option String) : FsM Unit := do
  if !(← get).isDir dir then return
  for name in (← get).children dir do
    let p := join dir name
    if (← get).isFile p then
      if let some q := newPath p then
        if (← get).isDir q then throw (.io Backup.isADirectory)
        modify (·.move p q)

/-- `rename_legacy_consignment_files`: the issued contracts in `assets` without an extension, the
received consignments with the legacy one and the sent consignments with the legacy name get
the `.rgb` extension. -/
def renameLegacyConsignmentFiles (walletDir : String) : FsM Unit := do
  renameFiles (join walletDir assetsDir) fun p =>
    if (extension? (baseName p)).isNone then some (withExtension p rgbBinExtension) else none
  for td in subdirs (← get) (join walletDir transfersDir) do
    renameFiles td fun p =>
      if extension? (baseName p) == some legacyRgbBinExtension then
        some (withExtension p rgbBinExtension)
      else none
    for ad in subdirs (← get) td do
      renameFiles ad fun p =>
        if baseName p == legacyConsignmentFile then some (join ad consignmentFile) else none

end Rgb.Lib.Upgrade
