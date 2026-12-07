import Rgb.Lib.ProxyClient
import Rgb.Lib.Multisig
import Rgb.Lib.Upgrade

/-!
# The wallet's lifecycle

`Wallet::new`, `Wallet::load`, dropping a wallet, `backup`, `backup_info` and `restore_backup`
over the wallet directories of the world's file system (`wallet/singlesig.rs`, `core.rs`,
`backup.rs`), and the directory of `MultisigWallet::new` (`wallet/multisig.rs`).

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
  { w with keys := { w.keys with mnemonic := none }, onlineId := none, evmChains := [],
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

/-- Commit a wallet's state to the database file of `dir`: a new snapshot, which the file names. -/
def writeDb (dir : String) (w : Wallet) : Net Unit := modify fun world =>
  { world with
    databases := world.databases ++ [w.stored]
    fs := world.fs.write (join dir dbFile) (.file (dbText world.databases.length)) }

/-- The wallet the database file of `dir` holds; `none` when there is no file. -/
def readDb (dir : String) : Net (Option Wallet) := do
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

/-- `setup_bdk` on a stored wallet: BDK's genesis check, then the public descriptors it stored,
the colored (external) one first. -/
def checkBdk (stored : Wallet) (data : WalletData) (keys : SinglesigKeys) : Result Unit := do
  if stored.data.bitcoinNetwork != data.bitcoinNetwork then throw .bitcoinNetworkMismatch
  let pub (k : SinglesigKeys) : Result WalletDescriptors :=
    (SinglesigKeys.buildDescriptors { k with mnemonic := none } data.bitcoinNetwork).map (·.1)
  let loaded ← pub stored.keys
  let expected ← pub keys
  let mismatch (keychain l e : String) : Error :=
    .internal s!"Descriptor mismatch for {keychain} keychain: loaded {l}, expected {e}"
  if loaded.colored != expected.colored then
    throw (mismatch "External" loaded.colored expected.colored)
  if loaded.vanilla != expected.vanilla then
    throw (mismatch "Internal" loaded.vanilla expected.vanilla)

/-- `setup_db`: the wallet the database file of `dir` holds, an empty database when there is
none, with the migrations it lacks applied and committed; the legacy consignment files are
renamed before the migration recording their extension. -/
def setupDb (dir : String) (data : WalletData) (keys : SinglesigKeys) : Net Wallet := do
  let stored ← match ← readDb dir with
    | some s => pure s
    | none => pure ({ data, keys, db := { migrations := [] } } : Wallet)
  let pending ← Net.ofResult (Upgrade.pendingMigrations stored.db)
  if pending.contains Upgrade.consignmentExtension then
    onFs (Upgrade.renameLegacyConsignmentFiles dir)
  let migrated := Upgrade.migrate (← Net.now) pending stored
  if !pending.isEmpty then writeDb dir migrated
  return migrated

/-- `setup_bdk`: a stored changeset is checked against the network and descriptors; without one
the wallet's BDK data is made and committed. -/
def setupBdk (dir : String) (stored : Wallet) (data : WalletData) (keys : SinglesigKeys) :
    Net Wallet := do
  if stored.db.hasBdkChangeset then
    Net.ofResult (checkBdk stored data keys)
    return stored
  let w := { stored with data, keys, db := { stored.db with hasBdkChangeset := true } }
  writeDb dir w
  return w

/-- `new_locked`: the steps of `Wallet::new` after the directory lock, which a failure releases;
the files written before it stay. The settings fixed at creation are checked before any reaches
the database; a wallet without a manifest but with a database predates manifests and was created
without address reuse. -/
def newLocked (data : WalletData) (keys : SinglesigKeys) (dir : String) : Net Wallet := do
  -- `setup_new_wallet`
  if data.maxAllocationsPerUtxo == 0 then throw .noMaxAllocationsPerUtxo
  onFs do
    FsM.io (·.createDirAll (join dir assetsDir))
    FsM.io (·.createDirAll (join dir mediaDirName))
    FsM.io (·.touch (join dir logFile))
  let requested := Manifest.ofSettings data keys
  let manifestPath := join dir walletManifestFile
  match ← onFs (FsM.readText manifestPath) with
  | some text => Net.ofResult ((Manifest.read text).bind (·.checkSettings requested))
  | none =>
    if (← get).fs.exists_ (join dir dbFile) then
      if data.addressReuseVanilla then
        throw (.walletSettingMismatch "address_reuse_vanilla" "false" "true")
      if data.addressReuseColoredAuto then
        throw (.walletSettingMismatch "address_reuse_colored_auto" "false" "true")
  let base ← setupBdk dir (← setupDb dir data keys) data keys
  -- `setup_rgb`
  if data.supportedSchemas.isEmpty then throw .noSupportedSchemas
  if data.bitcoinNetwork == .mainnet && !data.allowRecklessSchemas then
    if let some s := data.supportedSchemas.find? (!·.allowedOnMainnet) then
      throw (.cannotUseSchemaOnMainnet s)
  let stock := data.supportedSchemas.foldl (fun st s => st.importSchema s.rules) base.stock
  -- the manifest, then the lock for the wallet's lifetime
  modify fun world => { world with fs := world.fs.write manifestPath (.file requested.render) }
  modify fun world => { world with fs := { world.fs with locks := world.fs.locks ++ [dir] } }
  return { base with data, keys, stock, onlineId := none, evmChains := [], proxyAuthKeys := [] }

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
archived and encrypted; on error the previous `backup_info` row is put back. `salt` and `nonce`
stand for rgb-lib's random characters, `scryptParams` for those of `backup_customize`. -/
def backup (w : Wallet) (backupPath password salt nonce : String)
    (scryptParams : Backup.ScryptParams := {}) : Net Wallet := do
  let info := Backup.update (some w.db.backupInfo) true (← Net.now)
  let w' := { w with db := { w.db with backupInfo := info } }
  Lifecycle.writeDb w.walletDir w'
  match Backup.backupRaw (← get).fs w.walletDir backupPath password salt nonce scryptParams with
  | .ok fs => modify fun world => { world with fs := fs }; return w'
  | .error e => Lifecycle.writeDb w.walletDir w; throw e

end Wallet

/-- `MultisigWallet::new` on the world's file system: address reuse, the keys and the allocation
cap, then the lock of the directory its descriptors name, held from then on, the `assets`,
`media_files` and `hub_ops` directories and the log, then the BDK and RGB checks of
`MultisigKeys.checkNewWallet`. The wallet's state is a `Multisig.Party`; the result is its
directory. -/
def MultisigKeys.newWallet (k : MultisigKeys) (data : WalletData) : Net String := do
  if data.addressReuseVanilla || data.addressReuseColoredAuto then
    throw (.unsupportedAddressReuse "multisig wallets don't support it")
  let d ← Net.ofResult (k.buildDescriptors data.bitcoinNetwork)
  if data.maxAllocationsPerUtxo == 0 then throw .noMaxAllocationsPerUtxo
  let dir ← Lifecycle.onFs (Backup.lockWalletDir data.dataDir d.multisigDirName true)
  Lifecycle.onFs do
    FsM.io (·.createDirAll (join dir assetsDir))
    FsM.io (·.createDirAll (join dir mediaDirName))
    FsM.io (·.touch (join dir logFile))
    FsM.io (·.createDirAll (join dir hubOpsDir))
  let _ ← Net.ofResult (k.checkNewWallet data)
  modify fun world => { world with fs := { world.fs with locks := world.fs.locks ++ [dir] } }
  return dir

/-- `restore_backup(backup_path, password, target_dir)` on the world's file system; the log is
named by the world's clock. -/
def restoreBackup (backupPath password targetDir : String) : Net Unit := do
  Lifecycle.onFs (Backup.restore backupPath password targetDir (← Net.now))

end Rgb.Lib
