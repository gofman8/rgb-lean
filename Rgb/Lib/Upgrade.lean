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
    { b with operationSecretKey := none, broadcastDeadline := none, retentionDeadline := none }
  let stale := (d.batchTransfers.filter fun b =>
    !b.incoming && (b.status == .initiated || b.status == .waitingCounterparty)).map (·.idx)
  let d := { d with
    transfers := d.transfers.map transfer
    batchTransfers := d.batchTransfers.map batch
    endpoints := d.endpoints.map ({ · with kind := .recipientProxy }) }
  stale.foldl (fun d i => d.setBatchStatus i .failed now) d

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

/-! ## The legacy BDK file store -/

/-- A BDK changeset as a legacy file store keeps it: the network (which stands for its genesis
block too), the public descriptors and the last revealed index of each keychain. -/
structure BdkChangeset where
  network : Option BitcoinNetwork := none
  external : Option String := none
  internal : Option String := none
  lastRevealedExternal : Option Nat := none
  lastRevealedInternal : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

namespace BdkChangeset

/-- `ChangeSet::merge`: a later network or descriptor replaces an earlier one; a last revealed
index only grows. -/
def merge (a b : BdkChangeset) : BdkChangeset :=
  let top : Option Nat → Option Nat → Option Nat
    | some x, some y => some (max x y)
    | x, y => x <|> y
  { network := b.network <|> a.network, external := b.external <|> a.external
    internal := b.internal <|> a.internal
    lastRevealedExternal := top a.lastRevealedExternal b.lastRevealedExternal
    lastRevealedInternal := top a.lastRevealedInternal b.lastRevealedInternal }

/-- An entry in the model's text form: `key=value` items separated by spaces, with the keys
`network`, `external`, `internal`, `last_revealed_external`, `last_revealed_internal`. -/
def parse? (line : String) : Option BdkChangeset :=
  let networks : List BitcoinNetwork := [.mainnet, .testnet, .testnet4, .signet, .regtest,
    .signetCustom]
  ((line.splitOn " ").filter (· != "")).foldlM (init := ({} : BdkChangeset)) fun c item =>
    match item.splitOn "=" with
    | ["network", n] =>
      (networks.find? (Backup.networkName · == n)).map fun v => { c with network := some v }
    | ["external", d] => some { c with external := some d }
    | ["internal", d] => some { c with internal := some d }
    | ["last_revealed_external", i] => i.toNat?.map ({ c with lastRevealedExternal := some · })
    | ["last_revealed_internal", i] => i.toNat?.map ({ c with lastRevealedInternal := some · })
    | _ => none

end BdkChangeset

/-- The magic bytes rgb-lib gives its BDK file stores: the store's name (`BDK_DB_NAME`). -/
def bdkMagic : Bytes := Bytes.ofString bdkDbName

/-- The bytes a zip archive starts with, all the model knows of a backup file's. -/
def zipSignature : Bytes := [80, 75, 3, 4]

/-- `StoreError::InvalidMagicBytes`'s text for a file starting with `got`. -/
def invalidMagic (got : Bytes) : String :=
  s!"file has invalid magic bytes: expected={bdkMagic} got={got}"

/-- `read_exact`'s text for a file that ends before the bytes it reads. -/
def shortRead : String := "failed to fill whole buffer"

/-- `Store::load` of a store's text: its magic bytes, then the aggregate of its entries, one per
line; a torn entry ends the dump with bincode's error and the aggregate of the entries before. -/
def loadStore (text : String) : Except (Option BdkChangeset × String) (Option BdkChangeset) := do
  let bytes := Bytes.ofString text
  if bytes.length < bdkMagic.length then
    throw (none, s!"io error trying to read file: {shortRead}")
  if bytes.take bdkMagic.length != bdkMagic then
    throw (none, invalidMagic (bytes.take bdkMagic.length))
  let lines := ((text.drop bdkMagic.length).toString.splitOn "\n").filter (· != "")
  let mut acc : Option BdkChangeset := none
  for l in lines do
    let some c := BdkChangeset.parse? l
      | throw (acc, s!"bincode error while reading entry io error: {shortRead}")
    acc := some ((acc.map (·.merge c)).getD c)
  return acc

/-- `import_legacy_bdk_store`: the changesets of the legacy stores of `dir` that exist, the
signing wallet's then the watch-only one's, merged, and the stores read in full, which are
removed once the import is committed; a torn store gives the entries before the tear and
stays, one failing before any entry is an internal error. -/
def importLegacyBdkStore (dir : String) : FsM (Option BdkChangeset × List String) := do
  let mut acc : Option BdkChangeset := none
  let mut complete : List String := []
  for name in [bdkDbName, bdkDbName ++ "_watch_only"] do
    let path := join dir name
    let some node := (← get).get? path | continue
    let loaded : Except (Option BdkChangeset × String) (Option BdkChangeset) := match node with
      | .file t => loadStore t
      | .dir => .error (none, s!"io error trying to read file: {Backup.isADirectory}")
      | .rgb f _ => .error (none, invalidMagic (f.head.take bdkMagic.length))
      | .backup _ _ => .error (none, invalidMagic zipSignature)
    let (cs, read) ← match loaded with
      | .ok cs => pure (cs, true)
      | .error (some cs, _) => pure (some cs, false)
      | .error (none, e) => throw (.internal s!"cannot read legacy BDK store \"{path}\": {e}")
    if let some c := cs then acc := some ((acc.map (·.merge c)).getD c)
    if read then complete := complete ++ [path]
  return (acc, complete)

/-- `Descriptor mismatch` of BDK's load for a keychain: the loaded and the expected descriptors. -/
def descriptorMismatch (keychain loaded expected : String) : Error :=
  .internal s!"Descriptor mismatch for {keychain} keychain: loaded {loaded}, expected {expected}"

/-- `load_wallet_no_persist` of a changeset that is not empty: its network, whose genesis must be
the wallet's (`BitcoinNetworkMismatch`), then the colored (external) descriptor, then the
vanilla (internal) one. -/
def checkChangeset (c : BdkChangeset) (network : BitcoinNetwork) (expected : WalletDescriptors) :
    Result Unit := do
  let some n := c.network | throw (.internal "loaded data is missing network type")
  if n != network then throw .bitcoinNetworkMismatch
  let some e := c.external
    | throw (.internal "loaded data is missing descriptor for External keychain")
  if e != expected.colored then throw (descriptorMismatch "External" e expected.colored)
  let i := c.internal.getD "None"
  if c.internal != some expected.vanilla then
    throw (descriptorMismatch "Internal" i expected.vanilla)

/-! ## The legacy filesystem stash -/

/-- `l` with `x` in place of the element of its key, or with `x` appended (an upsert). -/
def upsert {α κ : Type} [BEq κ] (key : α → κ) (x : α) (l : List α) : List α :=
  if l.any (key · == key x) then l.map fun y => if key y == key x then x else y else l ++ [x]

/-- `l` with `x` appended unless it holds it. -/
def insertNew {α : Type} [BEq α] (x : α) (l : List α) : List α :=
  if l.contains x then l else l ++ [x]

/-- `LegacyFsStore::load_*_v0` of `rgb/<name>.dat`: `strict_deserialize_from_file`'s text when
the file is missing or does not decode. -/
def readV0 (fs : Fs) (path : String) : Except String StrictData :=
  match fs.get? path with
  | none => .error Backup.notFound
  | some .dir => .error Backup.isADirectory
  | some (.rgb f _) => f.deserialize
  | some _ => .error ContainerFile.undecodable

/-- The legacy store of `rgbDir`: the stash, then its state, then its indexes. -/
def loadLegacyStore (fs : Fs) (rgbDir : String) :
    Result (MemStashV0 × MemStateV0 × MemIndexV0) := do
  let fail (what e : String) : Error := .internal s!"cannot load legacy RGB {what}: {e}"
  let stash ← match readV0 fs (join rgbDir "stash.dat") with
    | .ok (.stashV0 s) => pure s
    | .ok _ => throw (fail "stash" ContainerFile.undecodable)
    | .error e => throw (fail "stash" e)
  let state ← match readV0 fs (join rgbDir "state.dat") with
    | .ok (.stateV0 s) => pure s
    | .ok _ => throw (fail "state" ContainerFile.undecodable)
    | .error e => throw (fail "state" e)
  let index ← match readV0 fs (join rgbDir "index.dat") with
    | .ok (.indexV0 i) => pure i
    | .ok _ => throw (fail "index" ContainerFile.undecodable)
    | .error e => throw (fail "index" e)
  return (stash, state, index)

/-- `migrate_assignment`: the seal as defined, on the witness when it names the witness of the
assignment, explicit otherwise. -/
def allocRow (cid : ContractId) (oa : OutputAssignment) : AllocRow :=
  { contractId := cid, opout := oa.opout, vout := oa.outpoint.vout, bundleId := oa.bundleId
    state := oa.state
    sealTxid := if oa.witness == some oa.outpoint.txid then none else some oa.outpoint.txid }

/-- The contract of an opout in the legacy index: through its operation's bundle, else as the
genesis' own. -/
def contractOfOpout (stash : MemStashV0) (index : MemIndexV0) (o : Opout) : Option ContractId :=
  ((index.opBundle.lookup o.op).bind fun b => index.bundleContract.lookup b) <|>
    (stash.geneses.find? (·.2.id == o.op)).map (·.1)

/-- `migrate_rgb_fs_to_db`'s writes into the stash, in rgb-lib's order: geneses, bundles,
witnesses (a bare txid cannot be resolved while opening), secret seals, witness statuses,
invalid operations, each contract's globals (a transition's through its bundle) and allocations,
outpoint and secret-seal opouts, operation bundles, inputs, bundle contracts and witnesses. -/
def migrateLegacyStash (stash : MemStashV0) (state : MemStateV0) (index : MemIndexV0)
    (s : Stock) : Result Stock := do
  let mut s := s
  for (_, g) in stash.geneses do
    s := { s with geneses := upsert (·.contractId) g s.geneses }
  for b in stash.bundles do
    s := { s with bundles := upsert (·.1) b s.bundles }
  for (t, w) in stash.witnesses do
    match w.intoV1 none with
    | .ok w => s := { s with witnesses := upsert (·.tx.txid) w s.witnesses }
    | .error e => throw (.internal s!"cannot migrate legacy RGB witness {t}: {e.text}")
  for g in stash.secretSeals do
    s := s.storeSecretSeal g
  for o in state.witnesses do
    s := { s with ords := upsert (·.1) o s.ords }
  for o in state.invalidOps do
    s := { s with invalidOps := insertNew o s.invalidOps }
  for (cid, cs) in state.contracts do
    for (ty, e) in cs.globals do
      let bundleId ← match e.ord.opOrd with
        | .genesis => pure none
        | .transition _ _ opid => match index.opBundle.lookup opid with
          | some b => pure (some b)
          | none => throw (.internal
              s!"legacy RGB index has no bundle for operation {opid} of contract {cid}")
      let row : GlobalRow := { contractId := cid, ty, ord := e.ord, value := e.value, bundleId }
      s := { s with globals := upsert (fun r => (r.contractId, r.ty, r.ord)) row s.globals }
    for oa in cs.rights ++ cs.fungibles ++ cs.data do
      let row := allocRow cid oa
      s := { s with allocs := upsert (fun r => (r.contractId, r.opout, r.sealTxid, r.vout)) row
                                s.allocs }
  for (cid, outs) in index.outpointOpouts do
    for (o, opouts) in outs do
      for op in opouts do
        s := { s with outpointOpouts := insertNew (cid, o, op) s.outpointOpouts }
  for (secret, opouts) in index.terminals do
    for op in opouts do
      let some cid := contractOfOpout stash index op
        | throw (.internal
            s!"legacy RGB index has no contract for operation {op.op} of secret seal {secret}")
      s := { s with secretOpouts := insertNew (cid, secret, op) s.secretOpouts }
  for ob in index.opBundle do
    s := { s with opBundle := upsert (·.1) ob s.opBundle }
  for (bid, b) in stash.bundles do
    for kt in b.knownTransitions do
      for i in kt.transition.inputs.toList do
        s := { s with opInputs := insertNew (i, kt.opid, bid) s.opInputs }
  for bc in index.bundleContract do
    s := { s with bundleContract := upsert (·.1) bc s.bundleContract }
  for (bid, ts) in index.bundleWitness do
    for t in ts do
      s := { s with bundleWitnesses := insertNew (bid, t) s.bundleWitnesses }
  return s

/-! ## Legacy consignment files -/

/-- The first byte of a container file's body: the version of a strict-encoded consignment. -/
def versionByte (f : ContainerFile) : Option UInt8 :=
  if f.head.length > 7 then f.head[7]? else match f.data with
    | .consignmentV0 _ => some 0
    | .other b => b.head?
    | _ => some 1

/-- `migrate_legacy_rgb_file` of a container file: a validated transfer is removed; a transfer,
a contract or a validated contract of the V0 layout is converted and saved as a plain V1 one;
anything else stays. -/
def migrateLegacyRgbFile (path : String) : FsM Unit := do
  -- a fascia saved as JSON is converted by rgb-lib; the model keeps no fascia file
  if baseName path == fasciaFile then return
  let some (.rgb f size) := (← get).get? path | return
  if f.head.take 4 != rgbFilePrefix || f.head.length < 7 then return
  let magic := (f.head.drop 4).take 3
  if magic == Bytes.ofString "VTF" then
    modify (·.remove path)
    return
  let transfer := magic == Bytes.ofString "TFR"
  if !transfer && magic != Bytes.ofString "CON" && magic != Bytes.ofString "VCO" then return
  if versionByte f != some 0 then return
  let some c := (if f.head.length > 7 then none else match f.data with
      | .consignmentV0 c => some c
      | _ => none)
    | throw (.internal
        s!"cannot decode legacy RGB consignment {path}: {ContainerFile.undecodable}")
  match c.intoV1 none with
  | .ok c => modify (·.write path (.rgb (c.save transfer) size))
  | .error e => throw (.internal s!"cannot convert legacy RGB consignment {path}: {e.text}")

/-- `visit_files` with `migrate_legacy_rgb_file` on each file below `dir`, in path order; an entry
past the first `maxEntries` is an internal error. -/
def migrateLegacyRgbFilesIn (dir : String) (maxEntries : Nat) : FsM Unit := do
  let mut visited := 0
  for (p, n) in (← get).below dir do
    visited := visited + 1
    if visited > maxEntries then
      throw (.internal
        s!"cannot migrate legacy RGB files: more than {maxEntries} entries found under {dir}")
    if n != .dir then migrateLegacyRgbFile p

/-- `migrate_legacy_rgb_files`: the consignment files below `assets` and `transfers`. -/
def migrateLegacyRgbFiles (walletDir : String) : FsM Unit := do
  for d in [assetsDir, transfersDir] do
    let dir := join walletDir d
    if (← get).isDir dir then migrateLegacyRgbFilesIn dir maxLegacyEntries

end Rgb.Lib.Upgrade
