import Rgb.Core.Collections

/-!
# rgb-lib constants

Limits, defaults and timing constants of the wallet library.
-/

namespace Rgb.Lib

/-! ## Limits and defaults -/

/-- Furthest invoice or operation expiration, in seconds from now (ten years). -/
def maxExpirationSecs : Nat := 10 * 365 * 24 * 60 * 60
/-- Clock skew tolerated between the wallet and a proxy, and the least lead of an
operation expiration over now. -/
def proxyClockSkewMarginSecs : Nat := 300
/-- An operation must expire this long before the earliest invoice it pays expires. -/
def invoiceExpirationMarginSecs : Nat := 2 * proxyClockSkewMarginSecs
/-- A recipient refuses a sender proxy that keeps data for less than this. -/
def minSenderRetentionGraceSecs : Nat := 86400
/-- A recipient waits this long after the broadcast deadline before failing. -/
def confirmationMarginSecs : Nat := 86400
/-- Most proof-of-work bits the wallet computes to post a consignment. -/
def maxPowDifficulty : Nat := 28
/-- Most attachments of a UDA token. -/
def maxAttachments : Nat := 20
/-- Most transport endpoints of an invoice or a recipient: each proxy enforces an invoice's quota
on its own, so with more the invoice could take more transfers than its quota. -/
def maxTransportEndpoints : Nat := 1
/-- Token index of every UDA the wallet issues. -/
def udaFixedIndex : Nat := 0
/-- Prefix of asset ids. -/
def assetIdPrefix : String := "rgb:"
/-- Most allocations of one asset a UTXO can hold and still be spent (bundle input map bound). -/
def maxUtxoAssetAllocations : Nat := Bound.u16
/-- Largest contract file `import_contract` accepts (16 MiB). -/
def maxContractSize : Nat := 16 * 1024 * 1024
/-- Default number of UTXOs `create_utxos` makes. -/
def utxoNum : Nat := 5
/-- Default size of each created UTXO, in sats. -/
def utxoSize : Nat := 1000
/-- Lowest fee rate, in sat/vB. -/
def minFeeRate : Nat := 1
/-- Highest fee rate: `fee_rate * 250` must fit in `u64`. -/
def maxFeeRate : Nat := 18446744073709551615 / 250
/-- Valid target blocks for fee estimation. -/
def minBlockEstimation : Nat := 1
def maxBlockEstimation : Nat := 1008
/-- Number of asset schemas rgb-lib knows. -/
def numKnownSchemas : Nat := 5
/-- Only wallet manifest version accepted by `load`. -/
def walletManifestVersion : Nat := 1
/-- Only backup version accepted by `restore_backup`. -/
def backupVersion : Nat := 1
/-- Only RGB proxy protocol version accepted. -/
def proxyProtocolVersion : String := "1.0"
/-- Stop gap of a full scan (`INDEXER_STOP_GAP`). -/
def indexerStopGap : Nat := 20
/-- Scripts an Esplora sync asks for at once (`INDEXER_PARALLEL_REQUESTS`). -/
def indexerParallelRequests : Nat := 5
/-- How long a fast sync watches the scripts of a dropped transaction (`DROPPED_TX_WATCH_SECS`). -/
def droppedTxWatchSecs : Nat := 14 * 24 * 60 * 60

/-! ## Wallet directory -/

/-- Log file of a wallet directory, left out of backups (`LOG_FILE`). -/
def logFile : String := "log"
/-- The legacy filesystem RGB store, which opening a wallet migrates into its database
(`RGB_RUNTIME_DIR`). -/
def rgbRuntimeDir : String := "rgb"
/-- Directory an interrupted RGB store migration leaves, left out of backups. -/
def rgbRuntimeDeletingDir : String := "rgb.deleting"
/-- Lock file an open wallet instance holds (`WALLET_LOCK_FILE`), left out of backups. -/
def walletLockFile : String := "wallet.lock"
/-- Marker of a restore in progress (`WALLET_RESTORE_MARKER`), left out of backups. -/
def walletRestoreMarker : String := "restore.in_progress"
/-- The wallet's settings (`WALLET_MANIFEST_FILE`). -/
def walletManifestFile : String := "wallet_manifest.json"
/-- Directories of imported assets and of media files (`ASSETS_DIR`, `MEDIA_DIR`). -/
def assetsDir : String := "assets"
def mediaDirName : String := "media_files"
/-- Directory of the transfer directories (`TRANSFERS_DIR`). -/
def transfersDir : String := "transfers"
/-- Extension of consignment and contract files (`RGB_BIN_EXTENSION`). -/
def rgbBinExtension : String := "rgb"
/-- A sent consignment (`CONSIGNMENT_FILE`). -/
def consignmentFile : String := s!"consignment_out.{rgbBinExtension}"
/-- A received consignment (`CONSIGNMENT_RCV_FILE`). -/
def consignmentRcvFile : String := s!"rcv_compose.{rgbBinExtension}"
/-- The unsigned PSBT of an operation (`UNSIGNED_PSBT_FILE`). -/
def unsignedPsbtFile : String := "unsigned.psbt"
/-- The fascia of an operation (`FASCIA_FILE`). -/
def fasciaFile : String := "fascia"
/-- Cache of the hub operations of a multisig wallet (`HUB_OPS_DIR`). -/
def hubOpsDir : String := "hub_ops"
/-- The extension received consignments had before `.rgb` (`LEGACY_RGB_BIN_EXTENSION`). -/
def legacyRgbBinExtension : String := "rgbc"
/-- The name sent consignments had before `consignmentFile` (`LEGACY_CONSIGNMENT_FILE`). -/
def legacyConsignmentFile : String := "consignment_out"
/-- The BDK file store of a wallet from before BDK's data moved into the database, and its magic
bytes (`BDK_DB_NAME`); the watch-only wallet's store adds `_watch_only`. -/
def bdkDbName : String := "bdk_db"
/-- Most entries the migration of the legacy consignment files walks in one directory tree
(`MAX_LEGACY_ENTRIES`). -/
def maxLegacyEntries : Nat := 100000

/-! ## Key derivation -/

/-- BIP purpose of the multisig account path. -/
def purposeMultisig : Nat := 86
/-- Colored coin type on mainnet and on every other network. -/
def coinRgbMainnet : Nat := 827166
def coinRgbTestnet : Nat := 827167
/-- Hardened account index. -/
def account : Nat := 0
/-- Colored and default vanilla keychain indexes. -/
def keychainRgb : Nat := 0
def keychainBtc : Nat := 0

/-! ## Backup encryption -/

def backupKeyLength : Nat := 32
def backupNonceLength : Nat := 19
/-- scrypt parameters of the backup key: `log_n`, `r`, `p`. -/
def scryptLogN : Nat := 17
def scryptR : Nat := 8
def scryptP : Nat := 1

end Rgb.Lib
