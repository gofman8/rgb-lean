import Rgb.Lib.ProxyClient
import Rgb.Lib.Upgrade

/-!
# The wallet's lifecycle

`Wallet::new`, `Wallet::load`, dropping a wallet, `backup`, `backup_info` and `restore_backup`
over the wallet directories of the world's file system (`wallet/singlesig.rs`, `core.rs`,
`backup.rs`), and `MultisigWallet::new` (`wallet/multisig.rs`).

A wallet directory is `<data dir>/<master fingerprint>`. An open wallet holds the directory's
lock for its lifetime, so a second instance, a load or a restore into it is refused. The
directory keeps the manifest of the settings the wallet was created with, the log, the `assets`
and `media_files` directories and the database. The database file holds the index of a snapshot
of the wallet in `World.databases`: its rows, stash, BDK indexes and the transfer directories its
operations read back. A snapshot never changes, so a backup or a copy of the file keeps the
state it was made with. rgb-lib commits every change at once; the model writes an open wallet's
snapshot when the wallet makes a backup and when it is closed, as nothing else reads the
database while the wallet holds the lock.
-/

namespace Rgb.Lib

open Backup (Fs FsM Manifest join norm dbFile)

/-- Text of a database file holding snapshot `k` of `World.databases`. -/
def dbText (k : Nat) : String := s!"rgb_lib_db {k}"

/-- sqlite's text for a database file that is not one. -/
def notADatabase : String := "file is not a database"

namespace Wallet

/-- What the database keeps of a wallet: all but the mnemonic and the online session. -/
def stored (w : Wallet) : Wallet :=
  { w with keys := w.keys.withoutMnemonic, onlineId := none, hub := none, evmChains := [],
           proxyAuthKeys := [] }

/-- `backup_info`: whether an operation came after the last backup. -/
def backupInfo (w : Wallet) : Bool := Backup.required (some w.db.backupInfo)

end Wallet

namespace Lifecycle

/-- Release the lock of a wallet directory: the wallet holding it is dropped. -/
def release (dir : String) (world : World) : World :=
  { world with fs := { world.fs with locks := world.fs.locks.erase dir } }

/-- A file system step as a wallet step. -/
def onFs {α : Type} (x : FsM α) : Net α := Net.ofFs x

/-- The database of `dir` takes a statement: one that refuses every statement fails it with
sea-orm's error (`Error::Database`). -/
def checkDb (dir : String) : Net Unit := do
  if let some e := (← get).brokenDatabases.lookup dir then throw (.database e)

/-- Commit a wallet's state to the database file of `dir`: a new snapshot, which the file names. -/
def writeDb (dir : String) (w : Wallet) : Net Unit := do
  checkDb dir
  modify fun world =>
    { world with
      databases := world.databases ++ [w.stored]
      fs := world.fs.write (join dir dbFile) (.file (dbText world.databases.length)) }

/-- The wallet the database file of `dir` holds; `none` when there is no file. -/
def readDb (dir : String) : Net (Option Wallet) := do
  checkDb dir
  let world ← get
  let snapshot? : Option Wallet := match world.fs.get? (join dir dbFile) with
    | some (.file t) => match t.splitOn " " with
      | ["rgb_lib_db", k] => k.toNat?.bind (world.databases[·]?)
      | _ => none
    | _ => none
  match world.fs.get? (join dir dbFile), snapshot? with
  | none, _ => return none
  | some _, some w => return some w
  | some _, none => throw (.database notADatabase)

/-- The public descriptors of a wallet's keys, which BDK stores. -/
def publicDescriptors (k : WalletKeys) (network : BitcoinNetwork) : Result WalletDescriptors :=
  match k with
  | .singlesig k => (SinglesigKeys.buildDescriptors { k with mnemonic := none } network).map (·.1)
  | .multisig _ d => .ok d

/-- `setup_bdk` on a stored wallet: BDK's genesis check, then the public descriptors it stored,
the colored (external) one first. -/
def checkBdk (stored : Wallet) (data : WalletData) (keys : WalletKeys) : Result Unit := do
  if stored.data.bitcoinNetwork != data.bitcoinNetwork then throw .bitcoinNetworkMismatch
  let loaded ← publicDescriptors stored.keys data.bitcoinNetwork
  let expected ← publicDescriptors keys data.bitcoinNetwork
  if loaded.colored != expected.colored then
    throw (Upgrade.descriptorMismatch "External" loaded.colored expected.colored)
  if loaded.vanilla != expected.vanilla then
    throw (Upgrade.descriptorMismatch "Internal" loaded.vanilla expected.vanilla)

/-- `setup_db`: the wallet the database file of `dir` holds, an empty database when there is
none, with the migrations it lacks applied and committed; the legacy consignment files are
renamed before the migration recording their extension. -/
def setupDb (dir : String) (data : WalletData) (keys : WalletKeys) : Net Wallet := do
  let stored ← match ← readDb dir with
    | some s => pure s
    | none => pure ({ data, keys, db := { migrations := [] } } : Wallet)
  let pending ← Net.ofResult (Upgrade.pendingMigrations stored.db)
  if pending.contains Upgrade.consignmentExtension then
    onFs (Upgrade.renameLegacyConsignmentFiles dir)
  let migrated := Upgrade.migrate (← Net.now) pending stored
  if !pending.isEmpty then writeDb dir migrated
  return migrated

/-- `setup_bdk`: a stored changeset is checked against the network and descriptors. Without one,
the legacy stores are imported and checked when they hold a changeset, else the wallet's BDK
data is made; it is committed, then the stores read in full are removed. A multisig descriptor
that repeats a key is refused as BDK reads it. -/
def setupBdk (dir : String) (stored : Wallet) (data : WalletData) (keys : WalletKeys) :
    Net Wallet := do
  if stored.db.hasBdkChangeset then
    Net.ofResult (checkBdk stored data keys)
    return stored
  let (imported, read) ← onFs (Upgrade.importLegacyBdkStore dir)
  if let some k := keys.multisig? then Net.ofResult (k.checkRepeatedKeys data.bitcoinNetwork)
  let w := { stored with data, keys, db := { stored.db with hasBdkChangeset := true } }
  let w ← match imported with
    | some c =>
      if c == {} then pure w
      else do
        let expected ← Net.ofResult (publicDescriptors keys data.bitcoinNetwork)
        Net.ofResult (Upgrade.checkChangeset c data.bitcoinNetwork expected)
        pure { w with coloredNext := (c.lastRevealedExternal.map (· + 1)).getD 0
                      vanillaNext := (c.lastRevealedInternal.map (· + 1)).getD 0 }
    | none => pure w
  writeDb dir w
  onFs (read.forM fun p => modify (·.remove p))
  return w

/-- `migrate_rgb_fs_to_db`: without a legacy store, what an interrupted run left retired is
removed. Otherwise the store's three files are migrated into the stash and committed, the legacy
consignment files are converted, and the store is retired (renamed), then removed. -/
def migrateRgbFs (dir : String) (w : Wallet) : Net Wallet := do
  let rgbDir := join dir rgbRuntimeDir
  let retired := join dir rgbRuntimeDeletingDir
  if !(← get).fs.exists_ rgbDir then
    modify fun world => { world with fs := world.fs.remove retired }
    return w
  let (stash, state, index) ← Net.ofResult (Upgrade.loadLegacyStore (← get).fs rgbDir)
  let stock ← Net.ofResult (Upgrade.migrateLegacyStash stash state index w.stock)
  let w := { w with stock }
  writeDb dir w
  onFs (Upgrade.migrateLegacyRgbFiles dir)
  modify fun world => { world with fs := (world.fs.move rgbDir retired).remove retired }
  return w

/-- `new_locked`: the steps of `Wallet::new` after the directory lock, which a failure releases;
the files written before it stay. The settings fixed at creation are checked before any reaches
the database; a wallet without a manifest but with a database predates manifests and was created
without address reuse. A multisig wallet has no manifest and makes its `hub_ops` directory. -/
def newLocked (data : WalletData) (keys : WalletKeys) (dir : String) : Net Wallet := do
  -- `setup_new_wallet`
  if data.maxAllocationsPerUtxo == 0 then throw .noMaxAllocationsPerUtxo
  onFs do
    FsM.io (·.createDirAll (join dir assetsDir))
    FsM.io (·.createDirAll (join dir mediaDirName))
    FsM.io (·.touch (join dir logFile))
  let requested? : Option Manifest := match keys with
    | .singlesig k => some (Manifest.ofSettings data k)
    | .multisig .. => none
  let manifestPath := join dir walletManifestFile
  match requested? with
  | none => onFs (FsM.io (·.createDirAll (join dir hubOpsDir)))
  | some requested =>
    match ← onFs (FsM.readText manifestPath) with
    | some text => Net.ofResult ((Manifest.read text).bind (·.checkSettings requested))
    | none =>
      if (← get).fs.exists_ (join dir dbFile) then
        if data.addressReuseVanilla then
          throw (.walletSettingMismatch "address_reuse_vanilla" "false" "true")
        if data.addressReuseColoredAuto then
          throw (.walletSettingMismatch "address_reuse_colored_auto" "false" "true")
  let base ← migrateRgbFs dir (← setupBdk dir (← setupDb dir data keys) data keys)
  -- `setup_rgb`
  if data.supportedSchemas.isEmpty then throw .noSupportedSchemas
  if data.bitcoinNetwork == .mainnet && !data.allowRecklessSchemas then
    if let some s := data.supportedSchemas.find? (!·.allowedOnMainnet) then
      throw (.cannotUseSchemaOnMainnet s)
  let stock := data.supportedSchemas.foldl (fun st s => st.importSchema s.rules) base.stock
  -- the manifest, then the lock for the wallet's lifetime
  if let some requested := requested? then
    modify fun world => { world with fs := world.fs.write manifestPath (.file requested.render) }
  modify fun world => { world with fs := { world.fs with locks := world.fs.locks ++ [dir] } }
  return { base with data, keys, stock, onlineId := none, hub := none, evmChains := []
                     proxyAuthKeys := []
                     acceptsReceivedMints := keys.multisig?.isNone }

end Lifecycle

namespace Wallet

/-- `Wallet::new`: the key checks, a positive allocation cap, the directory lock (the directory
is made), then the steps of `Lifecycle.newLocked`. -/
def new (data : WalletData) (keys : SinglesigKeys) : Net Wallet := do
  let _ ← Net.ofResult (keys.buildDescriptors data.bitcoinNetwork)
  if data.maxAllocationsPerUtxo == 0 then throw .noMaxAllocationsPerUtxo
  let dir ← Lifecycle.onFs (Backup.lockWalletDir data.dataDir keys.masterFingerprint true)
  Lifecycle.newLocked data keys dir

/-- `Wallet::load`: the directory lock (no directory is made), the manifest, which must name the
fingerprint, then the wallet `new` opens with the manifest's settings, the data directory as
given and the mnemonic given (watch-only without one). -/
def load (dataDir fingerprint : String) (mnemonic : Option String) : Net Wallet := do
  let dir ← Lifecycle.onFs (Backup.lockWalletDir dataDir fingerprint false)
  let path := join dir walletManifestFile
  let some text ← Lifecycle.onFs (FsM.readText path) | throw (.inexistentWalletManifest path)
  let m ← Net.ofResult (Manifest.read text)
  if m.masterFingerprint != fingerprint then throw .fingerprintMismatch
  let (data, keys) := m.toSettings dataDir mnemonic
  let _ ← Net.ofResult (keys.buildDescriptors data.bitcoinNetwork)
  Lifecycle.newLocked data keys dir

/-- Drop the wallet: its state goes to its database file and the directory lock is released. -/
def close (w : Wallet) (world : World) : World :=
  Lifecycle.release w.walletDir ((Lifecycle.writeDb w.walletDir w).exec world).2

/-- `backup(backup_path, password)`: the backup time is committed, then the wallet directory is
archived and encrypted, the wallet's files with it; on error the previous `backup_info` row is put
back. `salt` and `nonce` stand for rgb-lib's random characters, `scryptParams` for those of
`backup_customize`. -/
def backup (w : Wallet) (backupPath password salt nonce : String)
    (scryptParams : Backup.ScryptParams := {}) : Net Wallet := do
  let info := Backup.update (some w.db.backupInfo) true (← Net.now)
  let w' := { w with db := { w.db with backupInfo := info } }
  Lifecycle.writeDb w.walletDir w'
  match Backup.backupRaw (← get).fs w.walletDir backupPath password salt nonce scryptParams with
  | .ok fs =>
    modify fun world =>
      let held := (backupPath, w.fingerprint, world.filesOf w.walletDir)
      { world with fs, backupFiles := world.backupFiles.filter (·.1 != backupPath) ++ [held] }
    return w'
  | .error e => Lifecycle.writeDb w.walletDir w; throw e

end Wallet

/-- `MultisigWallet::new` on the world's file system: no address reuse, the keys and the
allocation cap, then the lock of the directory its descriptors name and the steps of
`Lifecycle.newLocked`: an existing directory is opened as `Wallet::new` opens one, its database
upgraded. -/
def MultisigKeys.newWallet (k : MultisigKeys) (data : WalletData) : Net Wallet := do
  if data.addressReuseVanilla || data.addressReuseColoredAuto then
    throw (.unsupportedAddressReuse "multisig wallets don't support it")
  let d ← Net.ofResult (k.buildDescriptors data.bitcoinNetwork)
  if data.maxAllocationsPerUtxo == 0 then throw .noMaxAllocationsPerUtxo
  let dir ← Lifecycle.onFs (Backup.lockWalletDir data.dataDir d.multisigDirName true)
  Lifecycle.newLocked data (.multisig k d) dir

/-- `restore_backup(backup_path, password, target_dir)` on the world's file system; the log is
named by the world's clock. The restored wallet directory gets the wallet files the backup holds. -/
def restoreBackup (backupPath password targetDir : String) : Net Unit := do
  Lifecycle.onFs (Backup.restore backupPath password targetDir (← Net.now))
  if let some (name, f) := (← get).backupFiles.lookup backupPath then
    modify (·.setFiles (Backup.join (Backup.norm targetDir) name) f)

end Rgb.Lib
