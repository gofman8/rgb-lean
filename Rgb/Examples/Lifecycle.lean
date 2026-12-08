import Rgb.Lib.Lifecycle
import Rgb.Lib.Operations
import Rgb.Examples.Wallet

/-!
# Wallet lifecycle scenarios

Wallets created, closed and opened again in the directories of a file system: the lock an open
wallet holds, the manifest `load` reads back, the settings `new` refuses to change, directories
from before the manifest, and the checks of the files a wallet finds. Backups and restores, of
directories and of a wallet's state, and a wallet recovered from its keys without a backup.
-/

namespace Rgb.Examples.LifecycleScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario

/-- A world whose file system has the data directory `/data`. -/
def disk : World := { chain := {}, now := 1700000000, fs := ({} : Backup.Fs).mkdirAll "/data" }

/-- The error of a step run on `world`; `none` when it succeeds. -/
def errorOf {α : Type} (x : Net α) (world : World) : Option Error :=
  match (x.exec world).1 with
  | .error e => some e
  | .ok _ => none

/-- The wallet a step opens and the world after it. -/
def opened (x : Net Wallet) (world : World) : Wallet × World :=
  let (r, world) := x.exec world
  (r.toOption.get!, world)

/-- `path` of `world` holding `text`. -/
def withFile (world : World) (path text : String) : World :=
  { world with fs := world.fs.write path (.file text) }

def k1 : SinglesigKeys := keysOf "lena"
def k2 : SinglesigKeys := keysOf "omar"
def fp1 : String := k1.masterFingerprint
def new1 : Wallet × World := opened (Wallet.new dataOf k1) disk
def w1 : Wallet := new1.1
def dir1 : String := w1.walletDir
def manifest1 : String := Backup.join dir1 walletManifestFile
def closed1 : World := w1.close new1.2

/-! ## `new` and the directory lock -/

-- the wallet directory: the lock the open wallet holds, the log, the assets and media
-- directories, the database and the manifest
#guard dir1 == "/data/" ++ fp1
#guard new1.2.fs.children dir1
  == ["assets", "log", "media_files", "rgb_lib_db", "wallet.lock", "wallet_manifest.json"]
#guard new1.2.fs.locks == [dir1]
-- a new wallet needs no backup
#guard !w1.backupInfo
-- the key checks and the allocation cap come first, then the data directory, then the lock
-- the open wallet holds, whatever the settings
#guard errorOf (Wallet.new { dataOf with dataDir := "" } k1) new1.2 == some .inexistentDataDir
#guard errorOf (Wallet.new { dataOf with maxAllocationsPerUtxo := 0 } k1) new1.2
  == some .noMaxAllocationsPerUtxo
#guard errorOf (Wallet.new dataOf { k1 with accountXpubColored := "" }) new1.2
  == some (.invalidPubkey Bip32.xpubParseError)
#guard errorOf (Wallet.new dataOf { k1 with accountXpubColored := "l1iI0" }) new1.2
  == some (.invalidPubkey Bip32.xpubParseError)
#guard errorOf (Wallet.new { dataOf with maxAllocationsPerUtxo := 6 } k1) new1.2
  == some (.walletAlreadyOpen dir1)
#guard errorOf (Wallet.new dataOf { k1 with mnemonic := none }) new1.2
  == some (.walletAlreadyOpen dir1)
-- closing releases the lock and keeps the lock file
#guard closed1.fs.locks == [] && closed1.fs.exists_ (Backup.join dir1 walletLockFile)
#guard errorOf (Wallet.new dataOf { k1 with mnemonic := some "" }) closed1
  matches some (.invalidMnemonic _)
#guard errorOf (Wallet.new dataOf { k1 with accountXpubColored := k2.accountXpubColored }) closed1
  == some .invalidBitcoinKeys
#guard errorOf (Wallet.new { dataOf with bitcoinNetwork := .testnet } k1) closed1
  == some .bitcoinNetworkMismatch
#guard errorOf (Wallet.new dataOf { k1 with masterFingerprint := "invalid" }) closed1
  == some .invalidFingerprint
#guard errorOf (Wallet.new dataOf { k1 with masterFingerprint := "badbadff" }) closed1
  == some .fingerprintMismatch
#guard errorOf (Wallet.new dataOf k1) closed1 == none

/-! ## `load` and the manifest -/

def kSig : Keys := generateKeys .signet .taproot 7
def keysSig : SinglesigKeys := .fromKeys kSig (some 2)
def dataSig : WalletData :=
  { bitcoinNetwork := .signet
    maxAllocationsPerUtxo := 1
    supportedSchemas := [.nia, .cfa]
    addressReuseVanilla := true
    addressReuseColoredAuto := true }
def sig : Wallet × World := opened (Wallet.new dataSig keysSig) disk
def sigLoaded : Wallet × World :=
  opened (Wallet.load "/data" kSig.masterFingerprint (some kSig.mnemonic)) (sig.1.close sig.2)

-- `load` needs only the data directory and the fingerprint: the manifest gives the settings
-- back, the mnemonic given makes the wallet able to sign
#guard sigLoaded.1.walletDir == sig.1.walletDir
#guard sigLoaded.1.data == dataSig && sigLoaded.1.keys == keysSig
#guard sigLoaded.1.data.databaseType == .sqlite
-- the descriptors are the ones the keys build, the same once loaded
#guard sigLoaded.1.getDescriptors == sig.1.getDescriptors
#guard (keysSig.buildDescriptors .signet).map (·.1) == .ok sig.1.getDescriptors
-- without a mnemonic it opens watch-only, with the witness version it was created with
def kSeg : Keys := generateKeys .regtest .segwitV0 8
def seg : Wallet × World := opened (Wallet.new dataOf (.fromKeys kSeg)) disk
#guard (opened (Wallet.load "/data" kSeg.masterFingerprint none) (seg.1.close seg.2)).1.keys
  == .singlesig (.fromKeysNoMnemonic kSeg)
-- the mnemonic comes and goes across opens, also for a wallet created watch-only
def watchOnly1 : Wallet × World := opened (Wallet.load "/data" fp1 none) closed1
#guard watchOnly1.1.keys.watchOnly
#guard (opened (Wallet.load "/data" fp1 k1.mnemonic) (watchOnly1.1.close watchOnly1.2)).1.keys == k1
def kWo : Keys := generateKeys .regtest .taproot 9
def wo : Wallet × World := opened (Wallet.new dataOf (.fromKeysNoMnemonic kWo)) disk
#guard (opened (Wallet.load "/data" kWo.masterFingerprint (some kWo.mnemonic))
  (wo.1.close wo.2)).1.keys == .singlesig (.fromKeys kWo)
-- `new` changes the settings not fixed at creation and writes them to the manifest
def data3 : WalletData := { dataOf with maxAllocationsPerUtxo := 3, supportedSchemas := [.nia] }
def updated : Wallet × World := opened (Wallet.new data3 { k1 with mnemonic := none }) closed1
#guard updated.1.keys.watchOnly
#guard (opened (Wallet.load "/data" fp1 none) (updated.1.close updated.2)).1.data == data3
-- settings fixed at creation: the witness version (same mnemonic), the network, the vanilla
-- keychain, address reuse, an xpub of watch-only keys; refused, the manifest stays as it was
def kSame : SinglesigKeys :=
  .fromKeys ((restoreKeys .regtest (k1.mnemonic.getD "") .segwitV0).toOption.getD default)
#guard errorOf (Wallet.new dataOf kSame) closed1
  == some (.walletSettingMismatch "witness_version" "Taproot" "SegWitV0")
#guard ((Wallet.new dataOf kSame).exec closed1).2.fs.get? manifest1 == closed1.fs.get? manifest1
#guard errorOf (Wallet.new dataOf { k1 with vanillaKeychain := 2 }) closed1
  == some (.walletSettingMismatch "vanilla_keychain" "0" "2")
#guard errorOf (Wallet.new { dataOf with addressReuseVanilla := true } k1) closed1
  == some (.walletSettingMismatch "address_reuse_vanilla" "false" "true")
#guard errorOf (Wallet.new { dataOf with addressReuseColoredAuto := true } k1) closed1
  == some (.walletSettingMismatch "address_reuse_colored_auto" "false" "true")
#guard errorOf (Wallet.new dataOf
    { k1 with mnemonic := none, accountXpubColored := k2.accountXpubColored }) closed1
  == some (.walletSettingMismatch "account_xpub_colored" s!"\"{k1.accountXpubColored}\""
    s!"\"{k2.accountXpubColored}\"")
-- a wallet created with address reuse keeps it: turning it off is refused
def reuse : World := sig.1.close sig.2
#guard errorOf (Wallet.new { dataSig with addressReuseColoredAuto := false } keysSig) reuse
  == some (.walletSettingMismatch "address_reuse_colored_auto" "true" "false")

/-! ## Manifests and directories `load` refuses -/

/-- `closed1` with its manifest's text `text`. -/
def withManifest (text : String) : World := withFile closed1 manifest1 text
def m1 : Backup.Manifest := .ofSettings dataOf k1
def loadErr (world : World) : Option Error := errorOf (Wallet.load "/data" fp1 none) world

#guard errorOf (Wallet.load "/inexistent/data/dir" "deadbeef" none) disk
  == some .inexistentDataDir
#guard loadErr (withManifest (Backup.Manifest.render { m1 with version := 255 }))
  == some (.unsupportedWalletManifestVersion "255")
#guard loadErr (withManifest (Backup.Manifest.render { m1 with maxAllocationsPerUtxo := 0 }))
  == some .noMaxAllocationsPerUtxo
#guard loadErr (withManifest "invalid manifest") == some (.internal Backup.Manifest.notObject)
#guard loadErr (withManifest (m1.render.replace "Regtest" "Moon"))
  == some (.internal "invalid value for field `bitcoin_network`")
#guard loadErr (withManifest (m1.render.replace "master_fingerprint" "fingerprint"))
  == some (.internal "missing field `master_fingerprint`")
-- the database type has no default: an unknown or missing one is refused
#guard loadErr (withManifest (m1.render.replace "Sqlite" "Postgres"))
  == some (.internal "invalid value for field `database_type`")
#guard loadErr (withManifest (m1.render.replace "database_type" "db_type"))
  == some (.internal "missing field `database_type`")
-- a manifest without the reckless setting loads it as off
#guard (opened (Wallet.load "/data" fp1 none)
  (withManifest (m1.render.replace "allow_reckless_schemas=false\n" ""))).1.data == dataOf
-- a mnemonic that does not derive the manifest's xpubs
#guard errorOf (Wallet.load "/data" fp1 k2.mnemonic) closed1 == some .invalidBitcoinKeys
-- a manifest naming another wallet, copied into this directory
def dir2 : String := "/data/" ++ k2.masterFingerprint
def both : World := let (w, world) := opened (Wallet.new dataOf k2) closed1; w.close world
#guard errorOf (Wallet.load "/data" k2.masterFingerprint none)
  (withFile both (Backup.join dir2 walletManifestFile) m1.render) == some .fingerprintMismatch
-- a manifest that cannot be read as text
#guard loadErr { closed1 with fs := (closed1.fs.remove manifest1).mkdirAll manifest1 }
  == some (.io Backup.isADirectory)
#guard loadErr { closed1 with fs := closed1.fs.write manifest1 (.backup none none) }
  == some (.io Backup.notUtf8)
-- a fingerprint is one directory name: refused before anything is written
def kids : World := { disk with fs := disk.fs.mkdirAll "/data/child" }
#guard ["", ".", "..", "child/..", "child/", "./child", "child/other", "/data"].all fun fp =>
  let (r, world) := (Wallet.load "/data" fp none).exec kids
  (match r with | .error .invalidFingerprint => true | _ => false) && world.fs == kids.fs

/-! ## Directories from before the manifest -/

/-- `closed1` without its manifest, as a wallet from before manifests. -/
def legacy : World := { closed1 with fs := closed1.fs.remove manifest1 }
#guard loadErr legacy == some (.inexistentWalletManifest manifest1)
-- created without address reuse: it cannot turn it on
#guard errorOf (Wallet.new { dataOf with addressReuseVanilla := true } k1) legacy
  == some (.walletSettingMismatch "address_reuse_vanilla" "false" "true")
#guard errorOf (Wallet.new { dataOf with addressReuseColoredAuto := true } k1) legacy
  == some (.walletSettingMismatch "address_reuse_colored_auto" "false" "true")
-- BDK's checks of what it stored: the network, then the descriptors
def pubDesc (k : SinglesigKeys) : WalletDescriptors :=
  ((SinglesigKeys.buildDescriptors { k with mnemonic := none } .regtest).map (·.1)).toOption.get!
#guard errorOf (Wallet.new { dataOf with bitcoinNetwork := .testnet } k1) legacy
  == some .bitcoinNetworkMismatch
#guard errorOf (Wallet.new dataOf { k1 with vanillaKeychain := 2 }) legacy
  == some (.internal s!"Descriptor mismatch for Internal keychain: loaded {(pubDesc k1).vanilla}, \
    expected {(pubDesc { k1 with vanillaKeychain := 2 }).vanilla}")
-- a database file that is not one
#guard errorOf (Wallet.new dataOf k1) (withFile legacy (Backup.join dir1 Backup.dbFile) "garbage")
  == some (.database notADatabase)
-- `new` writes the manifest, recording reuse off; `load` works again
def relegacy : World := let (w, world) := opened (Wallet.new dataOf k1) legacy; w.close world
#guard (opened (Wallet.load "/data" fp1 none) relegacy).1.data == dataOf

/-! ## Ownership -/

def k4 : SinglesigKeys := keysOf "ines"
def fp4 : String := k4.masterFingerprint
def dir4 : String := "/data/" ++ fp4
def ex0 : Wallet × World := opened (Wallet.new dataOf k4) disk
def exAddr : String × Wallet := ex0.1.getAddress disk.now
-- while it is open, no other `new` or `load` gets the directory, and its manifest stays
#guard [none, k4.mnemonic].all fun m =>
  errorOf (Wallet.load "/data" fp4 m) ex0.2 == some (.walletAlreadyOpen dir4)
#guard ((Wallet.load "/data" fp4 none).exec ex0.2).2.fs == ex0.2.fs
-- another data directory holds another instance of the same keys
#guard errorOf (Wallet.new { dataOf with dataDir := "/other" } k4)
  { ex0.2 with fs := ex0.2.fs.mkdirAll "/other" } == none
-- closed, it opens watch-only and keeps the addresses it handed out
def exWatch : Wallet × World := opened (Wallet.load "/data" fp4 none) (exAddr.2.close ex0.2)
def exWatchAddr : String × Wallet := exWatch.1.getAddress disk.now
#guard exWatch.1.keys.watchOnly && exWatchAddr.1 != exAddr.1
#guard errorOf (Wallet.new dataOf k4) exWatch.2 == some (.walletAlreadyOpen dir4)
-- the signing wallet opened next hands out the address after the watch-only one's
def exSign : Wallet × World :=
  opened (Wallet.load "/data" fp4 k4.mnemonic) (exWatchAddr.2.close exWatch.2)
#guard (exSign.1.getAddress disk.now).1 ==
  exSign.1.addressOf (exSign.1.vanillaScript exWatchAddr.2.vanillaNext)
#guard exWatchAddr.2.vanillaNext == 2

-- a directory another instance holds is neither read nor written, nor logged in
def k5 : SinglesigKeys := keysOf "ugo"
def dir5 : String := "/data/" ++ k5.masterFingerprint
def garbage : String := "must not be read or changed"
def held : World :=
  let fs := [walletLockFile, walletManifestFile, Backup.dbFile, "bdk_pending.json"].foldl
    (fun fs n => fs.write (Backup.join dir5 n) (.file garbage)) disk.fs
  { disk with fs := { fs with locks := [dir5] } }
#guard [Wallet.new dataOf k5, Wallet.load "/data" k5.masterFingerprint none].all fun x =>
  let (r, world) := x.exec held
  (match r with | .error (.walletAlreadyOpen d) => d == dir5 | _ => false) && world.fs == held.fs

-- a failed `new` releases the lock; its database stays, without a manifest
def k6 : SinglesigKeys := keysOf "vera"
def dir6 : String := "/data/" ++ k6.masterFingerprint
def failed6 : Result Wallet × World := (Wallet.new (dataOf []) k6).exec disk
#guard failed6.1 matches .error .noSupportedSchemas
#guard failed6.2.fs.locks == []
#guard failed6.2.fs.children dir6 == ["assets", "log", "media_files", "rgb_lib_db", "wallet.lock"]
#guard errorOf (Wallet.new dataOf k6) failed6.2 == none
-- the allocation cap is checked before any file is written
#guard ((Wallet.new { dataOf with maxAllocationsPerUtxo := 0 } k6).exec disk).2.fs == disk.fs
-- an existing lock file is kept as it is; one that is a directory fails the open
def k7 : SinglesigKeys := keysOf "yuri"
def lock7 : String := "/data/" ++ k7.masterFingerprint ++ "/" ++ walletLockFile
def lt : Wallet × World := opened (Wallet.new dataOf k7) (withFile disk lock7 "existing lockfile")
#guard (lt.1.close lt.2).fs.get? lock7 == some (.file "existing lockfile")
#guard errorOf (Wallet.load "/data" k7.masterFingerprint none)
  { disk with fs := disk.fs.mkdirAll lock7 } == some (.io Backup.isADirectory)
-- a file where the wallet directory goes
#guard errorOf (Wallet.new dataOf k7) (withFile disk ("/data/" ++ k7.masterFingerprint) "")
  == some (.io Backup.fileExists)
#guard errorOf (Wallet.load "/data" k7.masterFingerprint none)
  (withFile disk ("/data/" ++ k7.masterFingerprint) "") == some (.io Backup.notADirectory)

/-! ## Backups and restores -/

def salt : String := "abcdefghijklmnopqrstuvwx"
def nonce : String := "ABCDEFGHIJKLMNOPQRS"
def bak : Wallet × World := opened (w1.backup "/bak/w1.rgb" "pw" salt nonce) new1.2
def bakClosed : World := bak.1.close bak.2

-- a backup is not required after making one; the same file twice is refused
#guard !bak.1.backupInfo && bak.1.db.backupInfo.lastBackupTimestamp == disk.now
#guard errorOf (bak.1.backup "/bak/w1.rgb" "pw" salt nonce) bak.2
  == some (.fileAlreadyExists "/bak/w1.rgb")
-- restoring into the directory of the wallet: refused while it is open, then as it exists
#guard errorOf (restoreBackup "/bak/w1.rgb" "pw" "/data") bak.2 == some (.walletAlreadyOpen dir1)
#guard errorOf (restoreBackup "/bak/w1.rgb" "pw" "/data") bakClosed
  == some (.walletDirAlreadyExists dir1)
#guard errorOf (restoreBackup "/bak/w1.rgb" "wrong password" "/restored") bakClosed
  == some .wrongPassword
-- restored elsewhere, with the lock file, and loaded from there: the manifest came along
def restored : World := ((restoreBackup "/bak/w1.rgb" "pw" "/restored").exec bakClosed).2
def restoredDir : String := "/restored/" ++ fp1
#guard restored.fs.children restoredDir
  == ["assets", "media_files", "rgb_lib_db", "wallet.lock", "wallet_manifest.json"]
#guard restored.fs.children "/restored" == [fp1, "restore_1700000000"]
def reloaded : Wallet × World := opened (Wallet.load "/restored" fp1 k1.mnemonic) restored
#guard reloaded.1.walletDir == restoredDir && reloaded.1.data.dataDir == "/restored"
#guard reloaded.1.keys == k1 && reloaded.2.fs.locks == [restoredDir]
#guard reloaded.1.getDescriptors == w1.getDescriptors
-- the archive of a missing directory fails
#guard Backup.backupRaw disk.fs "/data/missing" "/bak/m.rgb" "pw" salt nonce
  == .error (.io s!"IO error for operation on /data/missing: {Backup.notFound}")
-- custom scrypt parameters (`backup_customize`) are kept in the backup
def custom : Backup.ScryptParams := { logN := 18, r := 9, p := 2 }
def bakCustom : World :=
  let (w, world) := opened (w1.backup "/bak/custom.rgb" "pw2" salt nonce custom) new1.2
  w.close world
#guard errorOf (restoreBackup "/bak/custom.rgb" "pw2" "/restored2") bakCustom == none

/-! ## Restore directories -/

def pub : Backup.PubData := { salt, nonce }
/-- A backup file of the archive `entries`, encrypted with the password `pw`. -/
def packaged (entries : List Backup.Entry) : Backup.Node :=
  let key := (Backup.deriveKey "pw" pub).toOption.getD default
  .backup (Backup.encrypt key (pub.noncePrefix?.getD []) (Backup.zipBytes entries)).toOption
    (some (.json pub))
def fpX : String := "abcd1234"
def dirX : String := "/t/abcd1234"
def zipX : String := "/bak/.tmp/backup.zip"
def entriesX : List Backup.Entry :=
  [{ name := "abcd1234/" }, { name := "abcd1234/restored", content := some "restored state" }]
/-- `disk` with the backup file `/bak/x.rgb` of `entries` and the files `files`. -/
def withBackup (entries : List Backup.Entry) (files : List (String × Backup.Node) := []) :
    World :=
  let base := (disk.fs.mkdirAll "/t").write "/bak/x.rgb" (packaged entries)
  { disk with fs := files.foldl (fun acc (p, n) => acc.write p n) base }
def restoreX (world : World) : Result Unit × World :=
  (restoreBackup "/bak/x.rgb" "pw" "/t").exec world

-- an empty wallet directory, or one holding only its lock file, is restored into; the lock file
-- is kept as it is
#guard [withBackup entriesX [(dirX, .dir)],
    withBackup entriesX [(dirX ++ "/wallet.lock", .file "persistent lockfile")]].all fun world =>
  let (r, world) := restoreX world
  r == .ok () && world.fs.get? (dirX ++ "/restored") == some (.file "restored state") &&
    (world.fs.get? (dirX ++ "/wallet.lock")).isSome && world.fs.children dirX ==
      ["restored", "wallet.lock"]
def kept : World :=
  (restoreX (withBackup entriesX [(dirX ++ "/wallet.lock", .file "persistent lockfile")])).2
#guard kept.fs.get? (dirX ++ "/wallet.lock") == some (.file "persistent lockfile")
-- an interrupted restore left its marker: constructors refuse the directory, unread; a restore
-- cleans it and restores
def interrupted : World := withBackup entriesX
  [(dirX ++ "/partial/nested", .dir), (dirX ++ "/" ++ walletRestoreMarker, .file ""),
    (dirX ++ "/wallet.lock", .file "persistent lockfile"),
    (dirX ++ "/" ++ walletManifestFile, .file "must not be read")]
#guard errorOf (Wallet.load "/t" fpX none) interrupted == some (.walletRestoreIncomplete dirX)
def keysX : SinglesigKeys := { k1 with masterFingerprint := fpX, mnemonic := none }
#guard errorOf (Wallet.new { dataOf with dataDir := "/t" } keysX) interrupted
  == some (.walletRestoreIncomplete dirX)
#guard (restoreX interrupted).1 == .ok ()
#guard (restoreX interrupted).2.fs.children dirX == ["restored", "wallet.lock"]
#guard (restoreX interrupted).2.fs.get? (dirX ++ "/wallet.lock")
  == some (.file "persistent lockfile")
-- an extraction that fails publishes nothing: the directory keeps only its lock file, which
-- `load` finds without a manifest; a whole archive is restored after it
def partialEntries : List Backup.Entry := entriesX ++
  [{ name := "abcd1234/restored/child", content := some "cannot create a child of a file" }]
def failedX : Result Unit × World := restoreX (withBackup partialEntries)
#guard failedX.1 == .error (.io Backup.notADirectory)
#guard failedX.2.fs.children dirX == ["wallet.lock"] && failedX.2.fs.children "/t"
  == ["abcd1234", "restore_1700000000"]
#guard errorOf (Wallet.load "/t" fpX none) failedX.2
  == some (.inexistentWalletManifest (dirX ++ "/" ++ walletManifestFile))
#guard (restoreX { failedX.2 with fs := failedX.2.fs.write "/bak/x.rgb" (packaged entriesX) }).1
  == .ok ()
-- an archive whose entries leave the wallet directory, name it as a file or hold its lock file
-- or restore marker, in any case, is refused before anything is extracted
#guard ["other/file", "abcd1234x/file", "abcd1234", "abcd1234/../other/file",
    "abcd1234/wallet.lock", "abcd1234/wallet.lock/child", "abcd1234/WALLET.LOCK",
    "abcd1234/Wallet.Lock/child",
    "abcd1234/restore.in_progress", "abcd1234/RESTORE.IN_PROGRESS/child"].all fun n =>
  let (r, world) := restoreX (withBackup [{ name := "abcd1234/" },
    { name := n, content := some "must not be restored" }])
  r == .error (.invalidFilePath zipX) && !world.fs.exists_ dirX
-- the archive's manifest must name the wallet directory; it is the only field read
def manifestX (fp : String) : Backup.Entry :=
  { name := "abcd1234/wallet_manifest.json"
    content := some s!"version=255\nmaster_fingerprint={fp}\nfuture_setting=true" }
#guard (restoreX (withBackup [{ name := "abcd1234/" }, manifestX "different"])).1
  == .error .fingerprintMismatch
#guard !(restoreX (withBackup [{ name := "abcd1234/" }, manifestX "different"])).2.fs.exists_ dirX
#guard (restoreX (withBackup [{ name := "abcd1234/" }, manifestX fpX])).1 == .ok ()
#guard (restoreX (withBackup [{ name := "abcd1234/" },
  { name := "abcd1234/wallet_manifest.json", content := some "{}" }])).1
  == .error (.internal Backup.Manifest.notObject)

/-! ## A wallet's state across opens and backups -/

def kA : SinglesigKeys := keysOf "anna"
def fpA : String := kA.masterFingerprint
def a0 : Wallet × World := opened (Wallet.new dataOf kA) disk
def fundA : String × Wallet := a0.1.getAddress disk.now
def worldA : World := { a0.2 with chain := (a0.2.chain.fund (scriptOf fundA.1) 100000 0).1 }
def onA : Wallet × Online × Result Unit := fundA.2.goOnline worldA
def oA : Online := onA.2.1
def createdA : Wallet × World × Nat :=
  (onA.1.createUtxos worldA oA false (feeRate := 1)).toOption.get!
def worldA1 : World := { createdA.2.1 with chain := createdA.2.1.chain.mine }
def issuedA : Wallet × AssetIFA :=
  (createdA.1.issueAssetIfa 1700000700 "INF" "Inflatable" 0 [100] [50]).toOption.get!
def inf : String := issuedA.2.assetId
-- an inflation, settled
def inflatedA : Wallet × World × OperationResult :=
  (issuedA.1.inflate worldA1 oA inf [30]).toOption.get!
def worldA2 : World := { inflatedA.2.1 with chain := inflatedA.2.1.chain.mine }
def settledA : Wallet := (inflatedA.1.refresh worldA2 oA).toOption.get!.1
-- the backup, then a restore elsewhere while the wallet stays open
def bakA : Wallet × World := opened (settledA.backup "/bak/a.rgb" "pw" salt nonce) worldA2
def worldR : World := ((restoreBackup "/bak/a.rgb" "pw" "/restored").exec bakA.2).2
/-- What is below `dir` in `fs`, by relative path, without the log. -/
def tree (fs : Backup.Fs) (dir : String) : List (String × Backup.Node) :=
  (fs.below dir).filterMap fun (p, n) =>
    if Backup.baseName p == logFile then none else some ((p.drop dir.length).toString, n)

#guard settledA.assetBalance inf == .ok ⟨130, 130, 130⟩
#guard !bakA.1.backupInfo
-- the restored directory is the wallet directory as it was backed up, its log left out
#guard tree worldR.fs ("/restored/" ++ fpA) == tree worldR.fs bakA.1.walletDir
-- an operation begun after the backup, then the wallet closed
def begunA : Wallet × InflateBeginResult := (bakA.1.inflateBegin worldR oA inf [10]).toOption.get!
def worldC : World := begunA.1.close worldR
-- opened again, the wallet has its assets, transfers and UTXOs, and goes online
def reopenedA : Wallet × World := opened (Wallet.load "/data" fpA kA.mnemonic) worldC
def onRe : Wallet × Online × Result Unit := reopenedA.1.goOnline reopenedA.2
#guard onRe.2.2 == .ok ()
#guard onRe.1.assetBalance inf == begunA.1.assetBalance inf
#guard onRe.1.listTransfers reopenedA.2 (.id inf) == begunA.1.listTransfers worldR (.id inf)
#guard onRe.1.listUnspents == begunA.1.listUnspents
-- its transfer directory is read back: the begun operation ends
#guard ((onRe.1.inflateEnd reopenedA.2 onRe.2.1 (onRe.1.signed begunA.2.psbt)).map
    (·.2.2.batchTransferIdx))
  == .ok (((begunA.1.db.batchByTxid? begunA.2.txid false).map (·.idx)).getD 0)
-- the restored wallet, opened where it was restored: the state of the backup, no backup
-- required, online again; the operation begun after the backup is unknown to it
def restoredA : Wallet × World :=
  opened (Wallet.new { dataOf with dataDir := "/restored" } kA) reopenedA.2
def onRest : Wallet × Online × Result Unit := restoredA.1.goOnline restoredA.2
#guard onRest.2.2 == .ok ()
#guard onRest.1.assetBalance inf == .ok ⟨130, 130, 130⟩ && !onRest.1.backupInfo
-- the same transfers, their files in the restored wallet directory
#guard onRest.1.listTransfers restoredA.2 (.id inf) ==
  (settledA.listTransfers worldA2 (.id inf)).map (·.map fun v =>
    { v with consignmentPath := v.consignmentPath.map (·.replace "/data/" "/restored/")
             psbtPath := v.psbtPath.map (·.replace "/data/" "/restored/") })
#guard ((onRest.1.inflateEnd restoredA.2 onRest.2.1 (onRest.1.signed begunA.2.psbt)).map
    (·.2.2.txid))
  == .error (.unknownTransfer (toString begunA.2.txid))
-- the restored wallet issues again, and an operation makes a backup required
#guard (onRest.1.issueAssetNia (worldC.now + 1) "NEW" "New" 0 [10]).map (·.1.backupInfo)
  == .ok true

/-! ## Recovery without a backup -/

-- a wallet of the same keys in a new data directory finds the bitcoins back: the colored
-- UTXOs, the ones holding assets included, are registered without allocations; the RGB
-- state is not found back
def recWorld : World := { world1 with fs := ({} : Backup.Fs).mkdirAll "/recover" }
def recovered : Wallet × World :=
  opened (Wallet.new { dataOf with dataDir := "/recover" } alice4.keys.singlesig?.get!) recWorld
def onRec : Wallet × Online × Result Unit := recovered.1.goOnline recovered.2
def colored (w : Wallet) : List Unspent :=
  (w.listUnspents).filter (·.utxo.colorable)
#guard onRec.2.2 == .ok ()
#guard (alice4.getBtcBalance world1 (some onl) false).map (·.2) == .ok onRec.1.btcBalance
#guard onRec.1.listAssets ==
  { nia := some [], uda := some [], cfa := some [], ifa := some [], bfa := some [] }
#guard onRec.1.assetBalance usdt == .error (.assetNotFound usdt)
#guard (colored onRec.1).map (·.utxo.outpoint) == (colored alice4).map (·.utxo.outpoint)
#guard (colored onRec.1).all (·.rgbAllocations.isEmpty)
#guard (colored alice4).any (!·.rgbAllocations.isEmpty)
/-- The UTXO holding Alice's asset. -/
def assetUtxo : Outpoint :=
  (((colored alice4).find? (!·.rgbAllocations.isEmpty)).get!).utxo.outpoint
-- it is an existing, unspent TXO, not waiting for a witness
#guard (onRec.1.db.txo? assetUtxo).map (fun t => (t.exists_, t.spent, t.pendingWitness))
  == some (true, false, false)
-- the transactions come back, each listed as incoming, as the types of the wallet's own were in
-- the lost database: the UTXO creation only spent its fee
#guard (onRec.1.listTransactions).map (·.all (·.transactionType == .incoming)) == .ok true
#guard (onRec.1.listTransactions).map (fun l => (l.find? (·.txid == assetUtxo.txid)).map fun t =>
  t.sent - t.received == t.fee) == .ok (some true)
-- the recovered UTXOs are free: an asset issued lands on them
#guard (onRec.1.issueAssetNia 1700000900 "REC" "Recovered" 0 [5]).map
  (fun (w, a) => (colored w).any (·.rgbAllocations.any (·.assetId == some a.assetId))) == .ok true

/-! ## Multisig wallets -/

def msData : WalletData := dataOf [.nia]
def msKeys : MultisigKeys :=
  ⟨[.ofKeys (generateKeys .regtest .taproot 11), .ofKeys (generateKeys .regtest .taproot 12)],
    2, 2⟩
def ms0 : Result Wallet × World := (msKeys.newWallet msData).exec disk
def msDir : String := (ms0.1.map (·.walletDir)).toOption.getD ""

-- the directory its descriptors name, locked: a second instance is refused until it is dropped
#guard ms0.2.fs.children msDir
  == ["assets", "hub_ops", "log", "media_files", "rgb_lib_db", "wallet.lock"]
#guard msDir == "/data/" ++ (msKeys.buildDescriptors .regtest).toOption.get!.multisigDirName
#guard errorOf (msKeys.newWallet msData) ms0.2 == some (.walletAlreadyOpen msDir)
#guard errorOf (msKeys.newWallet msData) (Lifecycle.release msDir ms0.2) == none
-- the allocation cap is checked before the lock, and before any file is written
#guard ((msKeys.newWallet { msData with maxAllocationsPerUtxo := 0 }).exec disk).2.fs == disk.fs
#guard errorOf (msKeys.newWallet { msData with maxAllocationsPerUtxo := 0 }) ms0.2
  == some .noMaxAllocationsPerUtxo
-- address reuse is refused first, an invalid threshold before the allocation cap
def msNoCap : WalletData := { msData with maxAllocationsPerUtxo := 0 }
#guard errorOf (msKeys.newWallet { msNoCap with addressReuseVanilla := true }) disk
  == some (.unsupportedAddressReuse "multisig wallets don't support it")
#guard errorOf ({ msKeys with thresholdColored := 3 }.newWallet msNoCap) disk
  == some (.invalidMultisigThreshold 3 2)
-- BDK refuses repeated keys once the directory is made, the schemas come after
def msRepeated : MultisigKeys := ⟨msKeys.cosigners.take 1 ++ msKeys.cosigners.take 1, 1, 1⟩
#guard errorOf (msRepeated.newWallet { msData with supportedSchemas := [] }) disk
  == some (.internal repeatedKeysError)
#guard errorOf (msKeys.newWallet { msData with supportedSchemas := [] }) disk
  == some .noSupportedSchemas
-- the wallet keeps the group keys and their descriptors, signs nothing and refuses mints
#guard ms0.1.map (fun w => (w.keys, w.keys.watchOnly, w.acceptsReceivedMints, w.isMultisig))
  == .ok (.multisig msKeys (msKeys.buildDescriptors .regtest).toOption.get!, true, false, true)
-- every cosigner derives the same scripts, whatever its data directory
def msOther : Result Wallet × World := (msKeys.newWallet { msData with dataDir := "/other" }).exec
  { disk with fs := disk.fs.mkdirAll "/other" }
#guard (msOther.1.map (·.coloredScript 3)) == ms0.1.map (·.coloredScript 3)
#guard (msOther.1.map (·.walletDir)) == .ok ("/other/" ++ msDir.drop 6)
-- dropped, the directory opens again with the wallet's database
def msClosed : World := ms0.1.toOption.get!.close ms0.2
#guard (msClosed.fs.locks.contains msDir, ms0.2.fs.locks.contains msDir) == (false, true)
#guard ((msKeys.newWallet msData).exec msClosed).1.map (·.db.migrations) == .ok migrationNames

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.LifecycleScenario
