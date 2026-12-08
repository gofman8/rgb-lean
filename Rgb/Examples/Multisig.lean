import Rgb.Lib.Multisig
import Rgb.Lib.Lifecycle
import Rgb.Lib.StateMachine
import Rgb.Examples.ProxyTransfer

/-!
# Keys, backups and a multisig group

Key derivation and mnemonics; backup encryption, `backup_info` and restore; then a
2-of-3 multisig group of wallets with a watch-only user, run through the hub: addresses,
UTXOs created with the cosigners' signatures, an issuance every wallet imports in order, a
send that needs two ACKs, operations discarded by NACKs, the order rules, transfer
decisions, a receive every wallet imports, a receive amount policy every wallet keeps, the
receive data cosigners import, a send failed before a cosigner processes it, an inflation and a
burn, a restored wallet, the files each wallet keeps, a recipient's NACK of a send the hub holds as
accepted, a hub that stops answering in the middle of an init and a legacy transfer while the hub
does not answer.
-/

namespace Rgb.Examples.Multisig

open Rgb Rgb.Lib Rgb.Lib.Bip32 Rgb.Lib.Multisig

instance : ScenarioStates Group := ⟨(·.parties), fun g => [g.world]⟩

/-! ## Keys -/

-- coin types: colored 827166 on mainnet and 827167 elsewhere; vanilla 0 and 1
#guard [coinType .mainnet true, coinType .regtest true, coinType .signet true]
  == [827166, 827167, 827167]
#guard [coinType .mainnet false, coinType .testnet false, coinType .testnet4 false] == [0, 1, 1]
-- account paths m/{84|86}'/coin'/0'; a keychain adds an unhardened step
#guard pathSteps (accountPath .taproot (coinType .regtest true)) == "/86'/827167'/0'"
#guard pathSteps (accountPath .segwitV0 (coinType .mainnet false)) == "/84'/0'/0'"
#guard pathSteps (keychainPath .taproot (coinType .testnet false) 3) == "/86'/1'/0'/3"
-- witness versions parse ignoring case, and print as they parse
#guard WitnessVersion.parse "TapRoot" == .ok .taproot
#guard WitnessVersion.parse "segwitv0" == .ok .segwitV0
#guard WitnessVersion.parse "nonsense" == .error (.invalidWitnessVersion "nonsense")
#guard [WitnessVersion.segwitV0, .taproot].all fun wv => WitnessVersion.parse wv.name == .ok wv

def k1 : Keys := generateKeys .regtest .taproot 0x0123456789abcdef0123456789abcdef
def k2 : Keys := generateKeys .regtest .taproot 0xfedcba9876543210fedcba9876543210
def words1 : List String := Bip39.splitWords k1.mnemonic

-- generation makes a 12-word mnemonic, and restoring it gives the same keys
#guard words1.length == Bip39.generatedWords
#guard restoreKeys .regtest k1.mnemonic .taproot == .ok k1
#guard k1.xpub.startsWith "tpub" && k1.masterFingerprint.length == 8
-- a key is its version prefix and a 64-bit fingerprint of its seed and path, in hex
#guard k1.xpub.length == "tpub".length + 16

/-- A phrase of `bits` bits of entropy. -/
def phrase (bits : Nat) : String := " ".intercalate (Bip39.ofEntropy 0xfeedfacecafe bits)

-- restore takes 12, 15, 18, 21 or 24 words
#guard [128, 160, 192, 224, 256].map (fun b => (Bip39.splitWords (phrase b)).length)
  == Bip39.wordCounts
#guard [128, 160, 192, 224, 256].all fun b => restoreKeys .regtest (phrase b) .taproot matches .ok _
-- any other word count is refused
#guard restoreKeys .regtest (phrase 128 ++ " w1") .taproot == .error (.invalidMnemonic
  "mnemonic has an invalid word count: 13. Word count must be 12, 15, 18, 21, or 24")
#guard restoreKeys .regtest "" .taproot == .error (.invalidMnemonic
  "mnemonic has an invalid word count: 0. Word count must be 12, 15, 18, 21, or 24")
-- a word outside the English list is refused with its position
#guard restoreKeys .regtest (" ".intercalate (words1.set 3 "w2048")) .taproot
  == .error (.invalidMnemonic "mnemonic contains an unknown word (word 3)")

/-- The words of `k1` with the last word's lowest bit flipped: a checksum bit. -/
def lastFlipped : String :=
  let i := (Bip39.find? (words1.getLastD "")).getD 0
  " ".intercalate (words1.set 11 (Bip39.word (if i % 2 == 0 then i + 1 else i - 1)))

-- the last word carries the checksum
#guard restoreKeys .regtest lastFlipped .taproot
  == .error (.invalidMnemonic "the mnemonic has an invalid checksum")

/-- The words of `k1` with extra whitespace. -/
def spaced : String := "  " ++ "\t ".intercalate words1 ++ " "

-- restore keeps the phrase as given; whitespace does not change the keys
#guard (restoreKeys .regtest spaced .taproot).map (·.mnemonic) == .ok spaced
#guard (restoreKeys .regtest spaced .taproot).map (·.accountXpubColored)
  == .ok k1.accountXpubColored

def k1w : Keys := (restoreKeys .regtest k1.mnemonic .segwitV0).toOption.getD default
def k1m : Keys := (restoreKeys .mainnet k1.mnemonic .taproot).toOption.getD default

-- another witness version: the same master key, other account keys
#guard k1w.xpub == k1.xpub && k1w.masterFingerprint == k1.masterFingerprint
#guard k1w.accountXpubColored != k1.accountXpubColored
  && k1w.accountXpubVanilla != k1.accountXpubVanilla
-- mainnet: the same fingerprint, `xpub` keys, and other account keys (other coin types)
#guard k1m.masterFingerprint == k1.masterFingerprint && k1m.xpub.startsWith "xpub"
#guard (Xpub.parse? k1m.accountXpubColored).map (·.key)
  != (Xpub.parse? k1.accountXpubColored).map (·.key)

/-- Text of the account xprv, the account xpub and the master fingerprint of `k1`'s mnemonic. -/
def accountData (network : BitcoinNetwork) (mnemonic : String) (colored : Bool) :
    Result (String × String × String) :=
  (getAccountData network mnemonic colored .taproot).map fun (x, p, f) =>
    (x.toString, p.toString, f)
-- each side's account keys are those the wallet's keys hold; the xprv is the xpub's node
#guard (accountData .regtest k1.mnemonic true).map (·.2)
  == .ok (k1.accountXpubColored, k1.masterFingerprint)
#guard (accountData .regtest k1.mnemonic false).map (·.2.1) == .ok k1.accountXpubVanilla
#guard (accountData .regtest k1.mnemonic true).map (fun (x, p, _) =>
  ((x.take 4).toString, (x.drop 4).toString == (p.drop 4).toString)) == .ok ("tprv", true)
-- mainnet keys take the main prefixes
#guard (accountData .mainnet k1.mnemonic true).map (fun (x, p, _) => ((x.take 4).toString, p))
  == .ok ("xprv", k1m.accountXpubColored)
-- a phrase that does not parse
#guard accountData .regtest "" true == .error (.invalidMnemonic
  "mnemonic has an invalid word count: 0. Word count must be 12, 15, 18, 21, or 24")
#guard accountData .regtest lastFlipped false
  == .error (.invalidMnemonic "the mnemonic has an invalid checksum")

/-! ### Key checks of `Wallet::new` -/

def ss1 : SinglesigKeys := .fromKeys k1
def wo1 : SinglesigKeys := .fromKeysNoMnemonic k1

/-- Whether the keys pass, and the wallet is watch-only. -/
def watchOnly? (k : SinglesigKeys) : Result Bool := (k.buildDescriptors .regtest).map (·.2)

#guard watchOnly? ss1 == .ok false
-- with a mnemonic the descriptors carry the private keys and the full origin path
#guard (ss1.buildDescriptors .regtest).map (·.1.colored.startsWith
  s!"tr([{k1.masterFingerprint}/86'/827167'/0'/0]tprv") == .ok true
#guard (ss1.buildDescriptors .regtest).map (·.1.vanilla.startsWith
  s!"tr([{k1.masterFingerprint}/86'/1'/0'/0]tprv") == .ok true
-- account xpubs that are not the mnemonic's
#guard watchOnly? { ss1 with accountXpubColored := k2.accountXpubColored }
  == .error .invalidBitcoinKeys
#guard watchOnly? { ss1 with accountXpubVanilla := k2.accountXpubVanilla }
  == .error .invalidBitcoinKeys
-- a fingerprint that is not the mnemonic's, or not a fingerprint
#guard watchOnly? { ss1 with masterFingerprint := k2.masterFingerprint }
  == .error .fingerprintMismatch
#guard watchOnly? { ss1 with masterFingerprint := "nothex!!" } == .error .invalidFingerprint
-- hex digits of either case
#guard watchOnly? { ss1 with masterFingerprint := k1.masterFingerprint.toUpper } == .ok false
-- an xpub that does not parse, checked before the mnemonic
#guard watchOnly? { ss1 with accountXpubColored := "invalid", mnemonic := some "w1" }
  == .error (.invalidPubkey "base58 encoding error")
#guard watchOnly? { ss1 with mnemonic := some "w1 w2" } == .error (.invalidMnemonic
  "mnemonic has an invalid word count: 2. Word count must be 12, 15, 18, 21, or 24")
-- an xpub of another network takes the wallet's network: there is no network check
#guard watchOnly?
    { ss1 with accountXpubColored := "x" ++ String.ofList (k1.accountXpubColored.toList.drop 1) }
  == .ok false
-- watch-only: the fingerprint must parse, and is not checked against the xpubs
#guard watchOnly? wo1 == .ok true
#guard watchOnly? { wo1 with masterFingerprint := k2.masterFingerprint } == .ok true
#guard watchOnly? { wo1 with masterFingerprint := "xyz" } == .error .invalidFingerprint
#guard (wo1.buildDescriptors .regtest).map (·.1.colored.startsWith
  s!"tr([{k1.masterFingerprint}/86'/827167'/0'/0]tpub") == .ok true

/-! ## Backups -/

def pfx : Bytes := Bytes.ofString "ABCDEFGHIJKLMNOPQRS"
def pub1 : Backup.PubData := { salt := "abcdefghijklmnopqrstuvwx", nonce := "ABCDEFGHIJKLMNOPQRS" }
def key1 : Digest := (Backup.deriveKey "pw" pub1).toOption.getD default
def key2 : Digest := (Backup.deriveKey "other" pub1).toOption.getD default
def plain : Bytes := List.replicate 300 7
def stream : List Backup.SealedChunk := (Backup.encrypt key1 pfx plain).toOption.getD []

-- chunks: 239 plaintext bytes, 255 sealed; the last chunk is shorter, empty for a multiple of 239
#guard Backup.chunkSealed == 255
#guard (Backup.chunks plain).map (·.length) == [239, 61]
#guard (Backup.chunks (List.replicate 478 7)).map (·.length) == [239, 239, 0]
-- the 24-byte nonce: the 19-byte prefix, the position as a big-endian u32, the last-chunk flag
#guard Backup.chunkNonce pfx 258 false == pfx ++ [0, 0, 1, 2, 0]
#guard pub1.noncePrefix? == some pfx
#guard ({ pub1 with nonce := "ABCDEFGHIJKLMNOPQRSTUV" }).noncePrefix? == some pfx
#guard stream.map (·.length) == [255, 77]
#guard stream.map (·.nonce) == [Backup.chunkNonce pfx 0 false, Backup.chunkNonce pfx 1 true]
-- the password's key decrypts; another password fails with wrongPassword
#guard Backup.decrypt key1 pfx stream == .ok plain
#guard Backup.decrypt key2 pfx stream == .error .wrongPassword
-- chunks out of order do not open
#guard Backup.decrypt key1 pfx stream.reverse == .error .wrongPassword
-- a stream cut at a chunk boundary decrypts without an error: no last chunk is checked
#guard Backup.decrypt key1 pfx (stream.take 1) == .ok (plain.take 239)
-- scrypt: the parameters rgb-lib uses are valid, others are refused
#guard ({} : Backup.ScryptParams) == ⟨17, 8, 1, 32⟩ && ({} : Backup.ScryptParams).check == .ok ()
#guard ({ r := 0 } : Backup.ScryptParams).check
  == .error (.internal "invalid params invalid scrypt parameters")
#guard ({ len := 65 } : Backup.ScryptParams).check
  == .error (.internal "invalid params invalid scrypt parameters")
-- another valid `len` gives the same key: scrypt's output is the 32-byte key buffer
#guard Backup.deriveKey "pw" { pub1 with scryptParams := { len := 16 } } == .ok key1

def wdir : String := "/data/a0592f23"
def fs0 : Backup.Fs :=
  [("wallet_manifest.json", "master_fingerprint=a0592f23"), ("log", "lines"),
    ("rgb.deleting/old", "old"), ("media_files/abcd", "img")].foldl
    (fun fs (p, c) => fs.write (Backup.join wdir p) (.file c)) {}
def fs1 : Backup.Fs := Backup.recordOperation fs0 wdir 100

-- a fresh wallet needs no backup; after an operation it does
#guard !Backup.backupRequired fs0 wdir && Backup.backupRequired fs1 wdir
-- the archive: the wallet directory first, without the log and the retired RGB store
#guard (Backup.zipDir fs1 wdir).map (·.name) == ["a0592f23/", "a0592f23/media_files/",
  "a0592f23/media_files/abcd", "a0592f23/rgb_lib_db", "a0592f23/wallet_manifest.json"]

def salt : String := "abcdefghijklmnopqrstuvwx"
def nonce : String := "ABCDEFGHIJKLMNOPQRS"
def fs2 : Backup.Fs := (Backup.backup fs1 wdir "/bak/w.rgb" "pw" 200 salt nonce).toOption.getD {}

-- the backup time is set before the archive is made: no backup is required
#guard Backup.readInfo fs2 wdir
  == some { lastBackupTimestamp := 200, lastOperationTimestamp := 100 }
#guard !Backup.backupRequired fs2 wdir
-- a backup onto an existing file, or to a path without a parent, is refused
#guard Backup.backup fs2 wdir "/bak/w.rgb" "pw" 300 salt nonce
  == .error (.fileAlreadyExists "/bak/w.rgb")
#guard Backup.backup fs1 wdir "" "pw" 300 salt nonce
  == .error (.io "provided file path has no parent")

def restored : Backup.Fs × Result Unit := Backup.restoreBackup fs2 "/bak/w.rgb" "pw" "/restore" 9

-- restore brings back the wallet directory and writes its log in the target
#guard restored.2 == .ok ()
#guard (restored.1.below "/restore").map (·.1) == ["/restore/a0592f23",
  "/restore/a0592f23/media_files", "/restore/a0592f23/media_files/abcd",
  "/restore/a0592f23/rgb_lib_db", "/restore/a0592f23/wallet.lock",
  "/restore/a0592f23/wallet_manifest.json", "/restore/restore_9"]
-- the restored wallet needs no backup until its next operation
#guard !Backup.backupRequired restored.1 "/restore/a0592f23"
#guard Backup.backupRequired (Backup.recordOperation restored.1 "/restore/a0592f23" 300)
  "/restore/a0592f23"

/-- `fs2` with the backup copied to `path`, changed by `f`. -/
def altered (path : String) (f : Backup.Node → Backup.Node) : Backup.Fs :=
  fs2.write path (f ((fs2.get? "/bak/w.rgb").getD .dir))

def version2 : Backup.Node → Backup.Node
  | .backup e (some (.json d)) => .backup e (some (.json { d with version := 2 }))
  | n => n

def cut : Backup.Node → Backup.Node
  | .backup (some s) p => .backup (some (s.take 1)) p
  | n => n

def len16 : Backup.Node → Backup.Node
  | .backup e (some (.json d)) => .backup e (some (.json { d with scryptParams := { len := 16 } }))
  | n => n

-- restore checks, in order: the backup file, its public data, the version, the password,
-- the decrypted archive, then the wallet directory
#guard (Backup.restoreBackup fs2 "/bak/none.rgb" "pw" "/restore" 9).2
  == .error (.invalidFilePath "/bak/none.rgb")
#guard (Backup.restoreBackup fs2 "/data/a0592f23/log" "pw" "/restore" 9).2
  == .error (.invalidFilePath "/data/a0592f23/log")
#guard (Backup.restoreBackup (altered "/bak/p.rgb" fun _ => .backup none none) "/bak/p.rgb" "pw"
  "/restore" 9).2 == .error (.io Backup.notFound)
#guard (Backup.restoreBackup (altered "/bak/v2.rgb" version2) "/bak/v2.rgb" "bad" "/restore" 9).2
  == .error (.unsupportedBackupVersion "2")
#guard (Backup.restoreBackup fs2 "/bak/w.rgb" "bad" "/data" 9).2 == .error .wrongPassword
#guard (Backup.restoreBackup (altered "/bak/cut.rgb" cut) "/bak/cut.rgb" "pw" "/restore" 9).2
  == .error (.invalidFilePath "/bak/.tmp/backup.zip")
-- public data naming another valid key length restores with the password
#guard (Backup.restoreBackup (altered "/bak/l16.rgb" len16) "/bak/l16.rgb" "pw" "/restore" 9).2
  == .ok ()
#guard (Backup.restoreBackup fs2 "/bak/w.rgb" "pw" "/data" 9).2
  == .error (.walletDirAlreadyExists "/data/a0592f23")
-- the target directory and the log stay when a check fails
#guard (Backup.restoreBackup fs2 "/bak/none.rgb" "pw" "/r2" 9).1.exists_ "/r2/restore_9"
-- extraction: names that climb out of the target are skipped, absolute ones made relative
#guard [Backup.enclosedName? "../escaped", Backup.enclosedName? "safe/../../escaped_nested",
  Backup.enclosedName? "/absolute", Backup.enclosedName? "safe/./file"]
  == [none, none, some "absolute", some "safe/file"]

/-! ## Multisig keys -/

def kA : Keys := generateKeys .regtest .taproot 0xa1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1
def kB : Keys := generateKeys .regtest .taproot 0xb2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2
def kC : Keys := generateKeys .regtest .taproot 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
def kD : Keys := generateKeys .regtest .taproot 0xd4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4
def xA : String := kA.accountXpubColored
def xB : String := kB.accountXpubColored
def xC : String := kC.accountXpubColored

def mkeys : MultisigKeys := ⟨[.ofKeys kA, .ofKeys kB, .ofKeys kC], 2, 2⟩
def descs : WalletDescriptors := (mkeys.buildDescriptors .regtest).toOption.getD default
def sorted (l : List String) : List String := l.mergeSort fun a b => decide (a ≤ b)
def coloredKey (k : Keys) : String := multisigKey k.masterFingerprint 827167 k.accountXpubColored 0

-- a cosigner key: the origin always claims purpose 86, then the xpub and the keychain
#guard coloredKey kA == s!"[{kA.masterFingerprint}/86'/827167'/0']{xA}/0/*"
-- tr(NUMS/0/*, multi_a(threshold, keys sorted as strings))
#guard descs.colored == trMultiA numsTpubTestnet 2 (sorted ([kA, kB, kC].map coloredKey))
#guard descs.colored.startsWith
  "tr(tpubD6NzVbkrYhZ4WLczPJWReQycCJdd6YVWXubbVUFnJ5KgU5MDQrD998ZJLSmaB7GVcCnJSDWpr"
-- the cosigners' order does not matter
#guard (MultisigKeys.mk [.ofKeys kC, .ofKeys kA, .ofKeys kB] 2 2).buildDescriptors .regtest
  == .ok descs
-- the vanilla side has its own keychain and threshold
#guard ((MultisigKeys.mk [.ofKeys kA (some 5)] 1 1).buildDescriptors .regtest).map (·.vanilla)
  == .ok (trMultiA numsTpubTestnet 1 [multisigKey kA.masterFingerprint 1 kA.accountXpubVanilla 5])
-- mainnet groups use the mainnet NUMS key
def mainKeys (k : Keys) : Keys := (restoreKeys .mainnet k.mnemonic .taproot).toOption.getD default
#guard ((MultisigKeys.mk [.ofKeys (mainKeys kA)] 1 1).buildDescriptors .mainnet).map
  (·.colored.startsWith ("tr(" ++ numsXpubMainnet ++ "/0/*,multi_a(1,")) == .ok true
-- 1 ≤ threshold ≤ count ≤ 255; the colored threshold is checked first
#guard (MultisigKeys.mk [] 1 1).buildDescriptors .regtest == .error .noCosignersSupplied
#guard (MultisigKeys.mk (List.replicate 256 (.ofKeys kA)) 1 1).buildDescriptors .regtest
  == .error .tooManyCosigners
#guard (MultisigKeys.mk (List.replicate 255 (.ofKeys kA)) 255 1).buildDescriptors .regtest
  matches .ok _
#guard { mkeys with thresholdColored := 0 }.buildDescriptors .regtest
  == .error (.invalidMultisigThreshold 0 3)
#guard { mkeys with thresholdVanilla := 4 }.buildDescriptors .regtest
  == .error (.invalidMultisigThreshold 4 3)
#guard { mkeys with thresholdColored := 5, thresholdVanilla := 0 }.buildDescriptors .regtest
  == .error (.invalidMultisigThreshold 5 3)

/-- The group with cosigner B replaced. -/
def withB (c : Cosigner) : MultisigKeys := { mkeys with cosigners := [.ofKeys kA, c, .ofKeys kC] }

-- a cosigner's fingerprint, xpubs and their network are checked, colored key first
#guard (withB { Cosigner.ofKeys kB with masterFingerprint := "invalid" }).buildDescriptors .regtest
  == .error (.invalidCosigner "invalid master_fingerprint 'invalid'")
#guard (withB { Cosigner.ofKeys kB with accountXpubColored := "invalid" }).buildDescriptors .regtest
  == .error (.invalidCosigner "invalid colored xpub 'invalid'")
#guard (withB { Cosigner.ofKeys kB with accountXpubVanilla := "invalid" }).buildDescriptors .regtest
  == .error (.invalidCosigner "invalid vanilla xpub 'invalid'")
#guard (withB { Cosigner.ofKeys kB with accountXpubColored := (mainKeys kB).accountXpubColored }
  ).buildDescriptors .regtest == .error (.invalidCosigner
    s!"colored xpub '{(mainKeys kB).accountXpubColored}' is for the wrong network")
#guard (withB { Cosigner.ofKeys kB with accountXpubVanilla := (mainKeys kB).accountXpubVanilla }
  ).buildDescriptors .regtest == .error (.invalidCosigner
    s!"vanilla xpub '{(mainKeys kB).accountXpubVanilla}' is for the wrong network")
-- multisig wallets refuse address reuse
def wdata : WalletData :=
  { bitcoinNetwork := .regtest, maxAllocationsPerUtxo := 5, supportedSchemas := [.nia] }
#guard mkeys.checkNewWallet { wdata with addressReuseColoredAuto := true }
  == .error (.unsupportedAddressReuse "multisig wallets don't support it")
#guard (mkeys.checkNewWallet wdata).map (·.2.length) == .ok 8
-- BDK refuses a side whose keys repeat: a cosigner listed twice, or two with the same fingerprint
-- and xpub; another fingerprint, or another vanilla keychain, makes another key
#guard (MultisigKeys.mk [.ofKeys kA, .ofKeys kB, .ofKeys kA] 2 2).checkNewWallet wdata
  == .error (.internal repeatedKeysError)
def bOnAVanilla : Cosigner :=
  { Cosigner.ofKeys kB with
    accountXpubVanilla := kA.accountXpubVanilla, masterFingerprint := kA.masterFingerprint }
#guard (withB bOnAVanilla).checkNewWallet wdata == .error (.internal repeatedKeysError)
#guard (withB { bOnAVanilla with vanillaKeychain := some 1 }).checkNewWallet wdata matches .ok _
#guard (withB { Cosigner.ofKeys kB with accountXpubColored := xA }).checkNewWallet wdata
  matches .ok _
/-- Cosigner A with its fingerprint in upper case. -/
def aUpper : Cosigner :=
  { Cosigner.ofKeys kA with masterFingerprint := kA.masterFingerprint.toUpper }
-- BDK reads a fingerprint as bytes: A again in upper case repeats A's keys, while A's xpubs
-- under a fingerprint of another value are other keys
#guard aUpper.masterFingerprint != kA.masterFingerprint
#guard (withB aUpper).checkNewWallet wdata == .error (.internal repeatedKeysError)
#guard (withB { aUpper with masterFingerprint := "00000000" }).checkNewWallet wdata matches .ok _
-- the shared setup checks the allocation cap before BDK reads the keys, the schemas after
#guard mkeys.checkNewWallet { wdata with maxAllocationsPerUtxo := 0 }
  == .error .noMaxAllocationsPerUtxo
#guard (withB aUpper).checkNewWallet { wdata with maxAllocationsPerUtxo := 0 }
  == .error .noMaxAllocationsPerUtxo
#guard (withB aUpper).checkNewWallet { wdata with supportedSchemas := [] }
  == .error (.internal repeatedKeysError)
#guard mkeys.checkNewWallet { wdata with supportedSchemas := [] } == .error .noSupportedSchemas
/-- A one-cosigner group on mainnet. -/
def mainGroup : MultisigKeys := ⟨[.ofKeys (mainKeys kA)], 1, 1⟩
/-- Wallet data on mainnet with IFA. -/
def mainData : WalletData :=
  { wdata with bitcoinNetwork := .mainnet, supportedSchemas := [.nia, .ifa] }
-- IFA and BFA need reckless schemas on mainnet
#guard mainGroup.checkNewWallet mainData == .error (.cannotUseSchemaOnMainnet .ifa)
#guard mainGroup.checkNewWallet { mainData with allowRecklessSchemas := true } matches .ok _
#guard mainGroup.checkNewWallet { mainData with supportedSchemas := [.nia, .uda, .cfa] }
  matches .ok _

-- cosigner strings: fingerprint, vanilla xpub, colored xpub, keychain
#guard (Cosigner.ofKeys kA).render
  == s!"{kA.masterFingerprint}:{kA.accountXpubVanilla}:{xA}:0"
#guard Cosigner.parse (Cosigner.ofKeys kA (some 2)).render == .ok (.ofKeys kA (some 2))
#guard Cosigner.parse (Cosigner.ofKeys kA).render == .ok (.ofKeys kA (some 0))
#guard Cosigner.parse "invalid"
  == .error (.invalidCosigner "expected 3 or 4 colon-separated parts, got 1")
#guard Cosigner.parse s!"abcd1234:{kA.accountXpubVanilla}:{xA}"
  == .error (.invalidCosigner "expected 3 or 4 colon-separated parts, got 3")
#guard Cosigner.parse s!"invalid:{kA.accountXpubVanilla}:{xA}:0"
  == .error (.invalidCosigner "invalid master_fingerprint 'invalid'")
#guard Cosigner.parse s!"abcd1234:invalid:{xA}:3"
  == .error (.invalidCosigner "invalid vanilla xpub 'invalid'")
#guard Cosigner.parse s!"abcd1234:{kA.accountXpubVanilla}:invalid:3"
  == .error (.invalidCosigner "invalid colored xpub 'invalid'")
#guard Cosigner.parse s!"abcd1234:{kA.accountXpubVanilla}:{xA}:256"
  == .error (.invalidCosigner "invalid vanilla_keychain value '256'")

/-! ## Operations and the hub's errors -/

#guard [OperationType.createUtxos, .issuance, .sendRgb, .sendBtc, .inflation, .blindReceive,
  .witnessReceive, .burn].map (·.code) == [1, 2, 3, 4, 5, 6, 7, 8]
-- issuances and receives are approved when posted; the others need votes
#guard [OperationType.issuance, .blindReceive, .witnessReceive].all (·.autoApproved)
#guard [OperationType.createUtxos, .sendBtc, .sendRgb, .inflation, .burn].all (!·.autoApproved)
-- bitcoin-only operations need the vanilla threshold, RGB operations the colored one
#guard (OperationType.sendBtc.threshold? 3 2, OperationType.burn.threshold? 3 2,
  OperationType.issuance.threshold? 3 2) == (some 2, some 3, none)
-- hub errors as rgb-lib reports them
#guard (HubError.cannotPost "x").toError == .multisigOperationInProgress
#guard (HubError.cannotRespond "x").toError
  == .multisigCannotRespondToOperation "Cannot respond to operation: x"
#guard (HubError.cannotMark "x").toError
  == .multisigCannotMarkOperationProcessed "Cannot mark operation as processed: x"
#guard HubError.transferStatusMismatch.toError == .multisigTransferStatusMismatch
#guard HubError.unauthorized.toError == .multisigHubService "Missing or invalid credentials"
#guard (HubError.mk "no name provided" "").toError == .multisigHubService "no name provided"
-- a file id is 32 bits of a digest of the file, in hex, where the hub takes its whole SHA-256
#guard (FileContent.media "bytes").fileId.length == 8

/-! ## A 2-of-3 group with a watch-only user -/

section Group

open Rgb.Examples.ProxyTransferScenario (wp endpoint mined bobReceive toProxy)

/-- The hub's URL. -/
def hubUrl : String := "https://hub.example"
/-- Data directories of cosigners A, B, C (wallets 0, 1, 2) and of a watch-only user (3). -/
def msDirs : List String := ["/msA", "/msB", "/msC", "/msW"]
def msData (dir : String) : WalletData :=
  { dataDir := dir, bitcoinNetwork := .regtest, maxAllocationsPerUtxo := 5
    supportedSchemas := [.nia, .cfa, .uda, .ifa] }
/-- The proxy world of the transfer scenarios with the hub and the data directories. -/
def world0 : World :=
  { wp with fs := msDirs.foldl (·.mkdirAll ·) wp.fs, hubs := [(hubUrl, .ofKeys mkeys)] }
/-- The four wallets of the group. -/
def made : List Wallet × World :=
  msDirs.foldl (fun (ws, world) d =>
    let (r, world) := (mkeys.newWallet (msData d)).exec world
    (ws ++ [r.toOption.get!], world)) ([], world0)
def g0 : Group := ⟨made.2, made.1⟩
-- every wallet of the group reports the descriptors the group keys build
#guard g0.parties.all (·.getDescriptors == descs)
/-- The users the hub tokens name. -/
def users : List HubUser := [.cosigner xA, .cosigner xB, .cosigner xC, .watchOnly]
/-- Run a call as wallet `i` and keep the group. -/
def step {α : Type} (g : Group) (i : Nat) (f : Online → WalletM α) : Group := (g.call i f).1
/-- The result of a call as wallet `i`. -/
def out {α : Type} (g : Group) (i : Nat) (f : Online → WalletM α) : Result α := (g.call i f).2
/-- Wallets `is` sync with the hub in turn. -/
def syncAll (g : Group) (is : List Nat) : Group := is.foldl (fun g i => step g i syncWithHub) g
/-- Every wallet goes online. -/
def allOnline (g : Group) : Group :=
  (List.range g.parties.length).foldl
    (fun g i => step g i fun _ => goOnline hubUrl (users.getD i .watchOnly)) g
def g1 : Group := allOnline g0
/-- The hub. -/
def hubOf (g : Group) : Hub := (g.world.hubs.lookup hubUrl).getD default
/-- A cosigner's signer: its singlesig wallet, which signs what the cosigner ACKs. -/
def signer (k : Keys) : Wallet := (Wallet.create (msData "/signers") (.fromKeys k)).toOption.get!
def sign (k : Keys) (p : Psbt) : Psbt := ((signer k).signPsbt (.ok p)).toOption.get!
/-- An ACK of operation `idx` with the PSBT `p` signed by `k`. -/
def ackBy (k : Keys) (idx : Nat) (p : Psbt) (o : Online) : WalletM OperationInfo :=
  respondToOperation o idx (.ack (.ok (sign k p)))
/-- The voting status of an operation of the group. -/
def status (acked nacked : List String) (my : Option Bool) : MultisigVotingStatus :=
  ⟨sorted acked, sorted nacked, 2, my⟩
/-- An outcome's shape: the operation's index and its kind. -/
def kindOf (r : Result (Option OperationInfo)) : Option (Nat × String) :=
  match r with
  | .ok (some i) => some (i.operationIdx, ((reprStr i.operation).takeWhile (· != '\n')).toString)
  | _ => none

/-- The group where no HTTP client can be built. -/
def unbuiltG : Group :=
  { g0 with world := { g0.world with clientBuildError := some "builder error" } }
/-- Wallet 0 online with a vanilla lookback and a failed witness receive grace of its own. -/
def lookback0 : Wallet := (step g0 0 fun _ => goOnline hubUrl (.cosigner xA)
  (vanillaSyncLookback := 5) (failedWitnessReceiveGraceSecs := 60)).party 0

-- the hub client is built after the URL check; the online options reach the shared `go_online`
#guard
  (out unbuiltG 0 (fun _ => goOnline "ftp://hub.example" (.cosigner xA))
    == .error (.multisigHubService "URL must be valid and start with http:// or https://")) &&
  (out unbuiltG 0 (fun _ => goOnline hubUrl (.cosigner xA))
    == .error (.restClientBuild "builder error")) &&
  (out g0 0 (fun _ => goOnline hubUrl (.cosigner xA) (indexer := .electrum "http://dead"))
    == .error (.invalidIndexer "not a valid electrum server")) &&
  (out g0 0 (fun _ => goOnline hubUrl (.cosigner xA) (proxyAuthKeys := [(endpoint, "zz")]))
    == .error (.invalidProxyAuthKey
      s!"expected a hex-encoded 32-byte Ed25519 seed for endpoint {endpoint}")) &&
  lookback0.vanillaSyncLookback == 5 && lookback0.failedWitnessReceiveGraceSecs == 60

#guard
  (g1.parties.map (·.hub.map (·.role)) == [some .cosigner, some .cosigner, some .cosigner,
    some .watchOnly]) &&
  -- going online checks the hub URL, the hub (its info as the token's user), then the version
  (out g0 0 (fun _ => goOnline "ftp://hub.example" (.cosigner xA))
    == .error (.multisigHubService "URL must be valid and start with http:// or https://")) &&
  (out g0 0 (fun _ => goOnline "https://" (.cosigner xA))
    == .error (.multisigHubService "URL must be valid and start with http:// or https://")) &&
  (out g0 0 (fun _ => goOnline "https://:80" (.cosigner xA))
    == .error (.multisigHubService "URL must be valid and start with http:// or https://")) &&
  (out g0 0 (fun _ => goOnline "https://nohub.example" (.cosigner xA))
    == .error (.multisigHubService "error sending request for url (https://nohub.example/info)")) &&
  -- the URL is parsed: the scheme in either case, a bracketed IPv6 host
  (["HTTPS://hub.example", "https://[2001:db8:0:0:0:0:0:1]:3000"].all fun u =>
    out { g0 with world := g0.world.withHub u (.ofKeys mkeys) } 0
      (fun _ => goOnline u (.cosigner xA)) matches .ok _) &&
  (["http:hub.example", "https:\\hub.example", " https://hub.example/ ",
    "https://u:p@hub.example:8080/api", "https://[::1]:3000", "https://hub%2Eexample"].all
    validHubUrl) &&
  (!["https://a b", "https://u@", "https://hub.example:65536", "https://hub.example:8x",
    "https://[::1", "https://[1:2]", "https://a%20b", "hub.example"].any validHubUrl) &&
  -- a host in brackets is a whole IPv6 address: eight groups, or fewer and one `::` for the rest
  (["https://[1:2:3:4:5:6:7:8]:3000", "https://[::ffff:1.2.3.4]", "https://[1::]"].all
    validHubUrl) &&
  (!["https://[::1:2:3:4:5:6:7:8]", "https://[1:2:3:4:5:6:7:8:9]", "https://[::12345]",
    "https://[ab:::ab]", "https://[::1]x", "https://[::1]]"].any validHubUrl) &&
  (out g0 0 (fun _ => goOnline hubUrl (.cosigner xA) "0.2") == .error (.multisigHubService
    "rgb-lib version mismatch: local version is 0.2 but hub requires 0.3")) &&
  (out g0 0 (fun _ => goOnline hubUrl (.cosigner kD.accountXpubColored))
    == .error (.multisigHubService "Missing or invalid credentials")) &&
  -- a wallet never online: every call that needs the hub or the session refuses
  (out g0 0 syncWithHub == .error .offline) &&
  (out g0 0 getAddress == .error .offline) &&
  (out g0 0 hubInfo == .error .offline) &&
  (out g0 0 (fun o => createUtxosInit o false) == .error .offline) &&
  (out g0 0 (fun o => issueAssetNia o "MSN" "Multisig NIA" 0 [1]) == .error .offline) &&
  (out g0 0 (fun o => blindReceive o none .any .whatever 2000000000 []) == .error .offline) &&
  (out g0 0 (fun o => respondToOperation o 1 .nack) == .error .offline) &&
  (out g0 0 (fun o => failTransfers o) == .error .offline) &&
  (out g0 0 (fun o => refresh o) == .error .offline) &&
  (out g0 0 (fun _ => getBtcBalance none) == .error .onlineNeeded)

/-! ### Addresses come from the hub -/

def gA1 : Group := step g1 0 getAddress
def gA2 : Group := step gA1 1 getAddress
def gA3 : Group := step gA2 1 getAddress
/-- The address text of vanilla index `i`. -/
def vanillaAt (i : Nat) : String := (g1.party 0).addressOf ((g1.party 0).vanillaScript i)

#guard
  -- each cosigner gets a fresh vanilla index; a watch-only user gets none
  (out g1 0 getAddress == .ok (vanillaAt 0) && out gA1 1 getAddress == .ok (vanillaAt 1)) &&
  (out g1 3 getAddress == .error .multisigUserNotCosigner) &&
  ((gA1.party 0).vanillaNext == 1 && (gA2.party 1).vanillaNext == 2) &&
  -- having revealed an address, a wallet reveals one index beyond the range it got
  (out gA2 1 getAddress == .ok (vanillaAt 2) && (gA3.party 1).vanillaNext == 4) &&
  -- a sync reveals up to the hub's last handed out index
  (((step gA3 0 syncWithHub).party 0).vanillaNext == 3) &&
  -- every wallet of the group has the same scripts
  ((List.range 4).all fun i => (g1.party i).coloredScript 2 == (g1.party 0).coloredScript 2) &&
  -- a new address is a change to back up
  ((gA1.party 0).db.backupInfo.lastOperationTimestamp == g1.world.now) &&
  ((hubOf g1).bumpAddressIndices (.cosigner xA) 0 true matches .error
    ⟨"Invalid count: must be greater than 0", _⟩)

/-! ### UTXOs created: two ACKs, each wallet executes -/

/-- A's first address, funded. -/
def gF : Group :=
  let s := (parseAddressStr (vanillaAt 0) .regtest).toOption.get!
  { gA1 with world := { gA1.world with chain := (gA1.world.chain.fund s 100000 7).1 } }
def utxosA (o : Online) : WalletM InitOperationResult := createUtxosInit o false (some 10)
def gU1 : Group := step gF 0 utxosA
def psbtU : Psbt := (out gF 0 utxosA).toOption.get!.psbt
def gU2 : Group := step (step gU1 1 syncWithHub) 1 (ackBy kB 1 psbtU)
def gU3 : Group := step (step gU2 2 syncWithHub) 2 (ackBy kC 1 psbtU)
def gU4 : Group := syncAll gU3 [0, 1, 3]
def gU : Group := { gU4 with world := mined gU4.world }

#guard
  -- ten colored outputs at the colored indices the hub handed out, and the change
  ((out gF 0 utxosA).map (·.operationIdx) == .ok 1 && (hubOf gU1).nextExternal == 10) &&
  (psbtU.tx.outputs.length == 11 && (List.range 10).all fun i =>
    psbtU.tx.outputs.any (·.script == (gF.party 0).coloredScript i)) &&
  -- the PSBT names the cosigners' keys of each input; a cosigner's signer signs its own
  (psbtU.inputs.all (·.leafOrigins.length == 3)) &&
  ((sign kB psbtU).inputs.all (·.tapScriptSigs.length == 1)) &&
  ((sign kB psbtU).inputs.all (·.finalWitness.isNone)) &&
  -- B reviews it, ACKs it: still pending; C's ACK approves it and C executes it
  (kindOf (out gU1 1 syncWithHub) == some (1, "Rgb.Lib.Multisig.Operation.toReview")) &&
  ((out (step gU1 1 syncWithHub) 1 (ackBy kB 1 psbtU)).map (·.operation)
    == .ok (.pending .createUtxos none (status [xB] [] (some true)))) &&
  ((out (step gU2 2 syncWithHub) 2 (ackBy kC 1 psbtU)).map (·.operation)
    == .ok (.completed .createUtxos (toString psbtU.txid) none (status [xB, xC] [] (some true)))) &&
  (gU3.world.chain.mempool.map (·.txid) == [psbtU.txid]) &&
  -- A, B and the watch-only user execute it as they sync: every wallet holds the ten UTXOs
  ([0, 1, 3].all fun i =>
    kindOf (out gU3 i syncWithHub) == some (1, "Rgb.Lib.Multisig.Operation.completed")) &&
  (gU.parties.all fun w => lastProcessed w == 1 &&
    ((w.listUnspents).filter (·.utxo.colorable)).length == 10)

/-! ### An issuance: approved at once, imported by every wallet in order -/

def issueA (o : Online) : WalletM AssetNIA := issueAssetNia o "MSN" "Multisig NIA" 0 [50, 70, 30]
def gI1 : Group := step gU 0 issueA
def nia : String := ((out gU 0 issueA).map (·.assetId)).toOption.getD ""
def gI : Group := syncAll gI1 [1, 2, 3]

#guard
  -- without UTXOs an issuance fails before it is posted
  (out gA1 0 issueA == .error .insufficientAllocationSlots) &&
  ((hubOf (step gA1 0 issueA)).operations.length == 0) &&
  (((hubOf gI1).operation? 2).map (·.status) == some .approved) &&
  (lastProcessed (gI1.party 0) == 2 && (hubOf gI1).lastProcessed xA == 2) &&
  -- B, C and the watch-only user import it on their next sync
  ([1, 2, 3].all fun i => out gI1 i syncWithHub == .ok (some ⟨2, xA, .issuanceCompleted nia⟩)) &&
  (gI.parties.all fun w => lastProcessed w == 2 &&
    ((w.listAssets).nia.getD []).map (·.assetId) == [nia] &&
    w.assetBalance nia == .ok ⟨150, 150, 150⟩) &&
  -- then they are in sync, and every cosigner marked it on the hub
  (out gI 1 syncWithHub == .ok none && [xA, xB, xC].all ((hubOf gI).lastProcessed · == 2)) &&
  (out gI 3 hubInfo
    == .ok { rgbLibVersion := "0.3", lastOperationIdx := some 2, userRole := .watchOnly }) &&
  -- the issued allocations sit on the same outpoints in every wallet
  (gI.parties.all fun w => (w.listUnspents.filter (!·.rgbAllocations.isEmpty)).map
    (·.utxo.outpoint) == ((gI.party 0).listUnspents.filter (!·.rgbAllocations.isEmpty)).map
    (·.utxo.outpoint)) &&
  -- the contract the hub holds, as `export_contract` writes it from any wallet
  (((hubOf gI).operation? 2).map (·.files.map (·.fileType)) == some [.consignment]) &&
  (((gI.party 3).exportContract gI.world nia "/msW").map (·.2)
    == .ok ("/msW/" ++ (nia.drop 4).toString ++ ".rgb")) &&
  (out gI 3 (fun o => issueAssetNia o "X" "X" 0 [1]) == .error .multisigUserNotCosigner)

/-! ### A send: two ACKs needed -/

/-- Bob's blind receive of 40 through the proxy. -/
def bobR : Wallet × World × ReceiveData := bobReceive TransferScenario.bob1 gI.world 40
def gS0 : Group := { gI with world := bobR.2.1 }
def toBob : Recipient := toProxy bobR.2.2 40
def opExp : Nat := gS0.world.now + 3600
def sendA (o : Online) : WalletM InitOperationResult :=
  sendInit o [(nia, [toBob])] false 1 1 opExp endpoint
def gS1 : Group := step gS0 0 sendA
def psbtS : Psbt := ((out gS0 0 sendA).map (·.psbt)).toOption.getD default
/-- The details of the send as wallet `i` reads them: the fascia in its `hub_ops` cache. -/
def detailsOf (i : Nat) : Option OperationDetails :=
  match out gS1 1 syncWithHub with
  | .ok (some ⟨_, _, .toReview _ _ (some d) _⟩) =>
    let id := (d.fasciaPath.splitOn "/").getLast!
    some { d with fasciaPath := hubOpsPath (gS1.party i) id }
  | _ => none
def detailsS : Option OperationDetails := detailsOf 1
def gS2 : Group := step (step gS1 1 syncWithHub) 1 (ackBy kB 3 psbtS)
def gS3 : Group := step gS2 0 (ackBy kA 3 psbtS)
def doneS (i : Nat) (my : Option Bool) : Multisig.Operation :=
  .completed .sendRgb (toString psbtS.txid) (detailsOf i) (status [xA, xB] [] my)
def gS4 : Group := syncAll gS3 [1, 2, 3]

#guard
  -- an out-of-band recipient is refused: a multisig wallet has no out-of-band exchange
  (out gS0 0 (fun o => sendInit o [(nia, [{ toBob with transportEndpoints := [] }])] false 1
    1 opExp endpoint) == .error .unsupportedTransportType) &&
  ((out gS0 0 sendA).map (·.operationIdx) == .ok 3) &&
  (((hubOf gS1).operation? 3).map (·.status) == some .pending) &&
  -- the begin took its change address from the hub; the initiator's post is no ACK
  ((hubOf gS1).nextExternal == (hubOf gS0).nextExternal + 1) &&
  (((hubOf gS1).operation? 3).map (·.votes.all (·.2.ack.isNone)) == some true) &&
  -- the hub holds its fascia, its data and its PSBT, with the operation seed
  (((hubOf gS1).operation? 3).map (·.files.map (·.fileType))
    == some [.fascia, .operationData, .operationPsbt]) &&
  -- one pending operation at a time: a second init is refused, its addresses stay taken
  (out gS1 0 (fun o => createUtxosInit o false (some 1)) == .error .multisigOperationInProgress) &&
  (out gS1 1 (fun o => sendBtcInit o (vanillaAt 0) 1000) == .error .multisigOperationInProgress) &&
  ((hubOf (step gS1 0 fun o => createUtxosInit o false (some 1))).nextExternal
    == (hubOf gS1).nextExternal + 1) &&
  -- a watch-only user cannot answer or initiate
  (out gS1 3 (fun o => respondToOperation o 3 .nack) == .error .multisigUserNotCosigner) &&
  (out gS1 3 (fun o => createUtxosInit o false) == .error .multisigUserNotCosigner) &&
  -- B syncs: the send is to review, with its PSBT and its details
  ((out gS1 1 syncWithHub).map (·.map (·.operation))
    == .ok (some (.toReview .sendRgb psbtS detailsS (status [] [] none)))) &&
  (detailsS.map (fun d => (d.minConfirmations, d.isDonation, d.burnReason))
    == some (1, false, none)) &&
  -- an ACK needs a PSBT that parses, with a signature, of the operation's transaction
  (out gS1 1 (fun o => respondToOperation o 3 (.ack (.ok psbtS)))
    == .error (.invalidPsbt "PSBT has no signatures")) &&
  (out gS1 1 (ackBy kB 3 psbtU) == .error (.invalidPsbt "PSBT unrelated to operation")) &&
  (out gS1 1 (fun o => respondToOperation o 3 (.ack (.error psbtParseError)))
    == .error (.invalidPsbt psbtParseError)) &&
  (out gS1 1 (fun o => respondToOperation o 9 .nack) == .error (.multisigOperationNotFound 9)) &&
  -- B's ACK is one of two: the send stays pending, B's sync returns it again
  ((out (step gS1 1 syncWithHub) 1 (ackBy kB 3 psbtS)).map (·.operation)
    == .ok (.pending .sendRgb detailsS (status [xB] [] (some true)))) &&
  ((out gS2 1 syncWithHub).map (·.map (·.operation))
    == .ok (some (.pending .sendRgb detailsS (status [xB] [] (some true))))) &&
  (lastProcessed ((step gS2 1 syncWithHub).party 1) == 2) &&
  (out gS2 1 (fun o => respondToOperation o 3 .nack)
    == .error (.multisigCannotRespondToOperation "already responded")) &&
  -- A's ACK reaches the threshold: the hub approves, A executes the send and marks it
  ((out gS2 0 (ackBy kA 3 psbtS)).map (·.operation) == .ok (doneS 0 (some true))) &&
  (((hubOf gS3).operation? 3).map (·.status) == some .approved) &&
  (lastProcessed (gS3.party 0) == 3) &&
  -- the hub lists B's PSBT twice and A's once: three PSBTs to combine
  (((hubOf gS3).operation? 3).map (fun op =>
    (((hubOf gS3).view op none).files.filter (·.fileType == .responsePsbt)).length) == some 3) &&
  -- C's NACK after the approval is refused and changes nothing
  (out gS3 2 (fun o => respondToOperation o 3 .nack)
    == .error (.multisigCannotRespondToOperation "not pending")) &&
  (hubOf (step gS3 2 fun o => respondToOperation o 3 .nack) == hubOf gS3) &&
  -- B, C and the watch-only user execute the send when they sync
  ((out gS3 1 syncWithHub).map (·.map (·.operation)) == .ok (some (doneS 1 (some true)))) &&
  ((out gS3 2 syncWithHub).map (·.map (·.operation)) == .ok (some (doneS 2 none))) &&
  ((out gS3 3 syncWithHub).map (·.map (·.operation)) == .ok (some (doneS 3 none))) &&
  -- every wallet has the send as batch 2, waiting for its recipient; the sync empties hub_ops
  (gS4.parties.all fun w => lastProcessed w == 3 &&
    (w.db.batch? 2).map (·.status) == some .waitingCounterparty) &&
  ((gS4.world.filesOf (gS4.party 1).walletDir).hubOps.isEmpty &&
    !(gS4.world.filesOf (gS4.party 0).walletDir).hubOps.isEmpty)

/-! ### Transfer decisions: the first one registered wins -/

/-- Bob refreshes: he ACKs the consignment on the sender proxy. -/
def bobAck : Wallet × World × List (Nat × RefreshedTransfer) :=
  (bobR.1.refresh gS4.world TransferScenario.bobO).toOption.get!
def gD0 : Group := { gS4 with world := bobAck.2.1 }
def gD1 : Group := step gD0 0 fun o => refresh o
def gD2 : Group := [1, 2, 3].foldl (fun g i => step g i fun o => refresh o) gD1
def gD : Group :=
  let g := { gD2 with world := mined gD2.world }
  [0, 1, 2, 3].foldl (fun g i => step g i fun o => refresh o) g
/-- The new status a refresh of wallet `i` gives batch 2. -/
def refreshed2 (g : Group) (i : Nat) : Result (Option TransferStatus) :=
  (out g i fun o => refresh o).map fun l => (l.lookup 2).bind (·.updatedStatus)

#guard
  -- before any decision the watch-only user waits
  (refreshed2 gD0 3 == .ok none) &&
  -- A accepts the send first (its recipient ACKed) and broadcasts it
  (refreshed2 gD0 0 == .ok (some .waitingConfirmations)) &&
  (((hubOf gD1).transferStatus.lookup 2).map (fun s => (s.cosignerXpub, s.accepted))
    == some (xA, true)) &&
  -- C can no longer register a failure; its fail refreshes the transfer, which moves on
  (out gD1 2 (fun _ => net ((gD1.party 2).setHubFailStatus 2))
    == .error .multisigTransferStatusMismatch) &&
  (out gD1 2 (fun o => failTransfers o (some 2)) == .error .cannotFailBatchTransfer) &&
  ((((step gD1 2 fun o => failTransfers o (some 2)).party 2).db.batch? 2).map (·.status)
    == some .waitingConfirmations) &&
  (out gD1 3 (fun o => failTransfers o (some 2)) == .error .multisigUserNotCosigner) &&
  -- the others follow the acceptance; once mined, every wallet settles the send
  ([1, 2, 3].all fun i => refreshed2 gD1 i == .ok (some .waitingConfirmations)) &&
  (gD.parties.all fun w => (w.db.batch? 2).map (·.status) == some .settled &&
    w.assetBalance nia == .ok ⟨110, 110, 110⟩) &&
  -- A's send: executed, accepted, settled, a path of the status machine
  (validPath false [.waitingCounterparty, .waitingConfirmations, .settled])

/-! ### NACKs: two of three discard -/

def gN1 : Group := step gD 0 fun o => createUtxosInit o false (some 1)
def gN2 : Group := step (step gN1 1 syncWithHub) 1 fun o => respondToOperation o 4 .nack
def gN3 : Group := step (step gN2 2 syncWithHub) 2 fun o => respondToOperation o 4 .nack
def gN4 : Group := step gN3 0 syncWithHub
def sendBtcA (o : Online) : WalletM InitOperationResult := sendBtcInit o (vanillaAt 0) 1000
def gN5 : Group := step gN4 0 sendBtcA
/-- Operation 5 discarded by B and C; every wallet in sync. -/
def gN : Group :=
  let g := step (step gN5 1 syncWithHub) 1 fun o => respondToOperation o 5 .nack
  let g := step (step g 2 syncWithHub) 2 fun o => respondToOperation o 5 .nack
  syncAll g [0, 1, 2, 3, 3]

#guard
  ((out (step gN1 1 syncWithHub) 1 fun o => respondToOperation o 4 .nack).map (·.operation)
    == .ok (.pending .createUtxos none (status [] [xB] (some false)))) &&
  -- the second NACK: the ACKs can no longer reach the threshold, the hub discards
  ((out (step gN2 2 syncWithHub) 2 fun o => respondToOperation o 4 .nack).map (·.operation)
    == .ok (.discarded .createUtxos none (status [] [xB, xC] (some false)))) &&
  (((hubOf gN3).operation? 4).map (·.status) == some .discarded) &&
  -- a cosigner that has not processed every operation cannot initiate
  (out gN3 0 sendBtcA == .error .multisigOperationInProgress) &&
  -- the initiator skips it when syncing: nothing is executed
  ((out gN3 0 syncWithHub).map (·.map (·.operation))
    == .ok (some (.discarded .createUtxos none (status [] [xB, xC] none)))) &&
  (lastProcessed (gN4.party 0) == 4 && (gN4.party 0).db.walletTransactions.length
    == (gN3.party 0).db.walletTransactions.length) &&
  -- a cosigner answers only the next operation it has to process: B has not processed 4
  (((hubOf gN5).operation? 5).map (·.status) == some .pending) &&
  (out gN5 1 (fun o => respondToOperation o 5 .nack) == .error
    (.multisigCannotRespondToOperation
      "Cannot respond to operation: operation is not the next one to be processed")) &&
  (gN.parties.all (lastProcessed · == 5) && (hubOf gN).lastOperationIdx == some 5) &&
  -- the hub refuses to mark a pending operation, or the same one twice, and an ACK without PSBT
  ((hubOf gS1).markProcessed (.cosigner xB) 3 matches .error
    ⟨"Cannot mark operation as processed: a pending operation cannot be marked as processed", _⟩) &&
  ((hubOf gI).markProcessed (.cosigner xB) 2 matches .error
    ⟨"Cannot mark operation as processed: already marked this operation as processed", _⟩) &&
  ((hubOf gS1).respond (.cosigner xB) 3 true none matches .error
    ⟨"Invalid request: ACK requires PSBT file", _⟩)

/-! ### A legacy operation blocks the sync -/

/-- The hub after A posts a send whose data lacks the operation key. -/
def legacyOp : PendingOp := { txid := psbtS.txid, tx := psbtS.tx, recipients := [(nia, [])] }
def legacyHub : Hub :=
  match (hubOf gN).postOperation (.cosigner xA) .sendRgb [(.fascia, .fascia default),
      (.operationData, .batchTransfer legacyOp), (.operationPsbt, .psbt psbtS)] (some "0a0b") with
  | .ok (_, h) => h
  | .error _ => hubOf gN
def gL : Group := { gN with world := gN.world.withHub hubUrl legacyHub }

#guard
  (out gL 1 syncWithHub == .error (.multisigLegacyOperation 6)) &&
  -- it is not marked processed, so every sync stops at it
  (out (step gL 1 syncWithHub) 1 syncWithHub == .error (.multisigLegacyOperation 6)) &&
  (lastProcessed ((step gL 1 syncWithHub).party 1) == 5)

/-! ### A witness receive every wallet imports, failed by its cosigner -/

def rcvC (o : Online) : WalletM ReceiveData :=
  witnessReceive o (some nia) .any .whatever (gN.world.now + 86400) [endpoint]
def gR1 : Group := step gN 2 rcvC
def recvC : ReceiveData := (out gN 2 rcvC).toOption.getD default
def gR2 : Group := syncAll gR1 [0, 1, 3]
def gR3 : Group := step gR2 2 fun o => failTransfers o (some recvC.batchTransferIdx)

#guard
  -- no out-of-band exchange; a receive amount policy other than `whatever` needs an amount
  (out gN 2 (fun o => witnessReceive o none .any .whatever (gN.world.now + 86400) [])
    == .error .unsupportedTransportType) &&
  (out gN 2 (fun o => blindReceive o none .any .exact (gN.world.now + 86400) [endpoint])
    == .error .noReceiveAmount) &&
  -- C's receive takes the next colored address from the hub; it is approved at once
  (recvC.address == some ((gN.party 2).addressOf
    ((gN.party 2).coloredScript (hubOf gN).nextExternal))) &&
  ((hubOf gR1).nextExternal == (hubOf gN).nextExternal + 1 && recvC.batchTransferIdx == 3) &&
  -- the others import it as batch 3 with the same receive data
  ([0, 1, 3].all fun i =>
    (out gR1 i syncWithHub).map (·.map (·.operation))
      == .ok (some (.witnessReceiveCompleted recvC))) &&
  (gR2.parties.all fun w => (w.db.batch? 3).map (·.status) == some .waitingCounterparty) &&
  -- C fails it first: the others fail it on their refresh
  (((gR3.party 2).db.batch? 3).map (·.status) == some .failed) &&
  ([0, 1, 3].all fun i => (out gR3 i fun o => refresh o).map (fun l =>
    (l.lookup 3).bind (·.updatedStatus)) == .ok (some .failed)) &&
  -- B's acceptance would now be a mismatch: it fails the transfer
  ((out gR3 1 fun _ => net ((gR3.party 1).hubAcceptStatus 3)) == .ok (some false))

/-- C's blind receive of 66 of the NIA asset, refusing any other amount. -/
def rcvPol (o : Online) : WalletM ReceiveData :=
  blindReceive o (some nia) (.fungible 66) .exact (gN.world.now + 86400) [endpoint]
def recvPol : ReceiveData := (out gN 2 rcvPol).toOption.getD default
def gPol : Group := syncAll (step gN 2 rcvPol) [0, 1, 3]
-- every cosigner's transfer keeps the receive amount policy
#guard gPol.parties.all fun w =>
  (w.db.transfers.find? (·.recipientId == some recvPol.recipientId)).map (·.receiveAmountPolicy)
    == some (some .exact)

/-! ### Receive data the cosigners import -/

/-- C's receive metadata with another invoice, seal or seed. -/
def rcvMeta (invoice : String) (secretSeal : Option GraphSeal) (seed : Option String) :
    ReceiveMetadata :=
  { invoice, expirationTimestamp := 2000, secretSeal, seed }
/-- C's receive data with another invoice, seal or seed. -/
def rcvData (invoice : String) (secretSeal : Option GraphSeal := none)
    (seed : Option String := some (seedHex "0c0d")) : List FileMetadata :=
  [FileMetadata.ofContent .operationData xC (.receive (rcvMeta invoice secretSeal seed))]
/-- `importReceive` on B's wallet. -/
def imported (witness : Bool) (files : List FileMetadata) : Result ReceiveData :=
  ((importReceive (gN.party 1) witness files).exec gN.world).1.map (·.2)


/-- The hub after C posts a witness receive whose invoice does not parse. -/
def badReceiveHub : Hub :=
  match (hubOf gN).postOperation (.cosigner xC) .witnessReceive
      [(.operationData, .receive (rcvMeta "rgb:inv" none (some (seedHex "0c0d"))))]
      (some (seedHex "0c0d")) with
  | .ok (_, h) => h
  | .error _ => hubOf gN
def gBad : Group := { gN with world := gN.world.withHub hubUrl badReceiveHub }

#guard
  -- the invoice is read first, before the seal and the seed
  (imported true (rcvData "rgb:inv") matches .error (.invalidInvoice _)) &&
  (imported false (rcvData "rgb:inv" none (some "zz")) matches .error (.invalidInvoice _)) &&
  -- then a blind receive needs its seal and a witness receive pays an output
  (imported false (rcvData recvC.invoice) == .error (unexpected "secret seal not found")) &&
  -- the seed comes last
  (imported true (rcvData recvC.invoice none (some "zz"))
    == .error (unexpected "invalid operation seed")) &&
  (imported true [] == .error (unexpected "receive data not found")) &&
  (imported true [FileMetadata.ofContent .operationData xC .invalid]
    == .error (unexpected "invalid receive data")) &&
  -- the recipient id and the public key are the invoice's, whatever the seed
  ((imported true (rcvData recvC.invoice)).map (fun d => (d.recipientId, d.publicKey))
    == .ok (recvC.recipientId, recvC.publicKey)) &&
  -- it fails before it is marked processed, so every sync stops at it
  (out gBad 1 syncWithHub matches .error (.invalidInvoice _)) &&
  (lastProcessed ((step gBad 1 syncWithHub).party 1) == 5)

/-! ### A send failed before a cosigner processes it -/

/-- A fails the send it executed; B has not processed it yet. -/
def gF1 : Group := step gS3 0 fun o => failTransfers o (some 2)

#guard
  (out gS3 0 (fun o => failTransfers o (some 2)) == .ok true) &&
  (((hubOf gF1).transferStatus.lookup 2).map (·.accepted) == some false) &&
  -- B's sync executes the send, then its refresh fails it as registered
  ((out gF1 1 syncWithHub).map (·.map (·.operation)) == .ok (some (doneS 1 (some true)))) &&
  ((((step gF1 1 syncWithHub).party 1).db.batch? 2).map (·.status) == some .failed)

/-! ### An approved operation the wallet's descriptors cannot finalize -/

/-- An ACK of `p` signed by a key outside the group. -/
def outsider (p : Psbt) : Psbt :=
  { p with inputs := p.inputs.map fun i =>
      { i with tapScriptSigs := [{ script := taprootScript kD.masterFingerprint "vanilla" 0
                                   msg := default, ty := 0 }] } }
def psbtO : Psbt := ((out gN 0 sendBtcA).map (·.psbt)).toOption.getD default
def gO1 : Group := step (step (step gN 0 sendBtcA) 1 syncWithHub) 1 (ackBy kB 6 psbtO)
def gO2 : Group := step gO1 0 fun o => respondToOperation o 6 (.ack (.ok (outsider psbtO)))

#guard
  -- the second ACK approves the operation, but B's signature alone does not satisfy `multi_a`
  (out gO1 0 (fun o => respondToOperation o 6 (.ack (.ok (outsider psbtO))))
    == .error .cannotFinalizePsbt) &&
  (((hubOf gO2).operation? 6).map (·.status) == some .approved) &&
  -- it is not marked processed: every sync stops there
  (out gO2 0 syncWithHub == .error .cannotFinalizePsbt && lastProcessed (gO2.party 0) == 5) &&
  -- NIA supports no burn: the begin refuses it, nothing is posted
  (out gN 0 (fun o => burnInit o nia 1 none) == .error (.unsupportedBurn .nia)) &&
  (out gN 0 (fun o => inflateInit o nia [5]) == .error (.unsupportedInflation .nia))

/-! ### Inflation and burn of an IFA asset -/

def ifaA (o : Online) : WalletM AssetIFA := issueAssetIfa o "MSI" "Multisig IFA" 0 [100] [60]
def gV1 : Group := syncAll (step gN 0 ifaA) [1, 2, 3]
def ifa : String := ((out gN 0 ifaA).map (·.assetId)).toOption.getD ""
/-- An operation of A, ACKed by B then A, every wallet then in sync. -/
def approved (g : Group) (idx : Nat) (f : Online → WalletM InitOperationResult) : Group :=
  let p := ((out g 0 f).map (·.psbt)).toOption.getD default
  let g := step (step (step g 0 f) 1 syncWithHub) 1 (ackBy kB idx p)
  syncAll (step g 0 (ackBy kA idx p)) [1, 2, 3]
def inflateA (o : Online) : WalletM InitOperationResult := inflateInit o ifa [25, 26]
def gV2 : Group := approved gV1 7 inflateA
def reason : String := String.ofList (List.replicate 64 'a')
def burnA (o : Online) : WalletM InitOperationResult := burnInit o ifa 50 (some reason)
def gV3 : Group := approved { gV2 with world := mined gV2.world } 8 burnA

#guard
  (gV1.parties.all fun w => w.assetBalance ifa == .ok ⟨100, 100, 100⟩) &&
  -- an inflation's details; every wallet executes it, its known supply grows by the amounts
  ((out (step gV1 0 inflateA) 1 syncWithHub).map (·.map fun i => match i.operation with
      | .toReview t _ (some d) _ => some (t, d.minConfirmations, d.burnReason)
      | _ => none) == .ok (some (some (.inflation, 1, none)))) &&
  (gV2.parties.all fun w => lastProcessed w == 7) &&
  (gV2.parties.all fun w => ((w.listAssets).ifa.getD []).map (·.knownCirculatingSupply)
    == [151]) &&
  -- a burn's details carry its reason; a reason that is not 32 bytes of hex is refused unposted
  ((out (step gV2 0 burnA) 1 syncWithHub).map (·.map fun i => match i.operation with
      | .toReview _ _ (some d) _ => d.burnReason
      | _ => none) == .ok (some (some reason))) &&
  (out gV2 0 (fun o => burnInit o ifa 50 (some "zz")) matches .error (.invalidBurnReason _)) &&
  ((hubOf (step gV2 0 fun o => burnInit o ifa 50 (some "zz"))).operations.length
    == (hubOf gV2).operations.length) &&
  (gV3.parties.all fun w => lastProcessed w == 8)

/-! ### A restored wallet resumes at its backup's sync point -/

/-- B's backup when it had processed the send. -/
def bakWorld : World :=
  (((gS4.party 1).backup "/bak/msB.rgb" "pw" "abcdefghijklmnopqrstuvwx" "ABCDEFGHIJKLMNOPQRS").exec
    gS4.world).2
def restoredWorld : World :=
  let fs := gN.world.fs.write "/bak/msB.rgb" ((bakWorld.fs.get? "/bak/msB.rgb").getD .dir)
  -- the database snapshot and the wallet files the backup holds
  ((restoreBackup "/bak/msB.rgb" "pw" "/restore").exec
    { gN.world with fs, databases := bakWorld.databases, backupFiles := bakWorld.backupFiles }).2
def restoredB : Result Wallet × World :=
  (mkeys.newWallet (msData "/restore")).exec { restoredWorld with fs := restoredWorld.fs }
def gB : Group :=
  let g : Group := ⟨restoredB.2, gN.parties ++ [restoredB.1.toOption.getD default]⟩
  step g 4 fun _ => goOnline hubUrl (.cosigner xB)

#guard
  -- the backup holds sync point 3; B went on to 5 afterwards
  (restoredB.1.map lastProcessed == .ok 3 && lastProcessed (gN.party 1) == 5) &&
  -- the restored wallet directory holds the files of the backup: the send's consignment
  ((restoredB.1.map fun w => ((restoredB.2.filesOf w.walletDir).sentConsignments psbtS.txid).length)
    == .ok 1) &&
  -- the restored wallet processes 4 again; marking it again on the hub is fine
  ((out gB 4 syncWithHub).map (·.map (·.operation))
    == .ok (some (.discarded .createUtxos none (status [] [xB, xC] (some false))))) &&
  (lastProcessed ((step gB 4 syncWithHub).party 4) == 4)

/-! ### A hub threshold the descriptors do not share -/

/-- The hub with thresholds of 1, against the wallets' descriptors of 2. -/
def hub1of3 : Hub := { hubOf gN with thresholdColored := 1, thresholdVanilla := 1 }
def gT1 : Group := { gN with world := gN.world.withHub hubUrl hub1of3 }
def g1of3 : Group := step gT1 0 sendBtcA
def psbt1 : Psbt := ((out gT1 0 sendBtcA).map (·.psbt)).toOption.getD default

#guard
  -- the initiator's ACK alone approves, but the hub lists its PSBT once and two are needed
  (out g1of3 0 (ackBy kA 6 psbt1) == .error (unexpected "insufficient PSBTs supplied")) &&
  (((hubOf (step g1of3 0 (ackBy kA 6 psbt1))).operation? 6).map (·.status) == some .approved) &&
  -- another cosigner's ACK is listed twice, enough to combine, not to finalize
  (out (step g1of3 1 syncWithHub) 1 (ackBy kB 6 psbt1) == .error .cannotFinalizePsbt)

/-! ### The offline API on the group's wallets -/

#guard
  -- `inspect_psbt` of the send's PSBT: its inputs and the change are the wallet's
  (((gS1.party 1).inspectPsbt (.ok psbtS)).map (fun i =>
    (i.inputs.all (·.isMine), i.outputs.any (·.isMine))) == .ok (true, true)) &&
  -- `finalize_psbt` of the combined ACKs gives every input its witness
  ((combinePsbts ((hubOf gS3).view (((hubOf gS3).operation? 3).getD default) none).files).map
    (fun p => ((gS3.party 3).finalizePsbt (.ok p)).isOk) == .ok true) &&
  (((gS3.party 3).finalizePsbt (.ok (sign kB psbtS))) == .error .cannotFinalizePsbt) &&
  -- the media directory of a multisig wallet
  ((gN.party 3).mediaDir == (gN.party 3).walletDir ++ "/media_files")

/-! ### Media: a CFA issuance posts its file, the other wallets save it -/

/-- A's media file. -/
def gM0 : Group :=
  { gN with world := { gN.world with fs := gN.world.fs.write "/msA/logo.txt" (.file "ms logo") } }
def cfaA (o : Online) : WalletM AssetCFA :=
  issueAssetCfa o "MS CFA" none 0 [10] (some "/msA/logo.txt")
def gM : Group := syncAll (step gM0 0 cfaA) [1, 2, 3]
/-- The issuance's files on the hub. -/
def cfaFiles : List FileMetadata := (((hubOf gM).operation? 6).map (·.files)).getD []
/-- `acceptIssuance` on B's wallet before the issuance. -/
def accepted (files : List FileMetadata) : Result String :=
  ((acceptIssuance (gN.party 1) files).exec gN.world).1.map (·.2)

#guard
  (cfaFiles.map (·.fileType) == [.consignment, .media]) &&
  (gM.parties.all fun w =>
    gM.world.fs.exists_ (Backup.join w.mediaDir (ProxyCrypto.sha256Hex "ms logo"))) &&
  -- the contract first, then as many media files as its attachments, each of their digests
  (accepted [] == .error (unexpected "issuance consignment not found")) &&
  (accepted [FileMetadata.ofContent .consignment xA .invalid]
    == .error (.internal "invalid contract")) &&
  (accepted (cfaFiles.filter (·.fileType == .consignment))
    == .error (unexpected "expected 1 media files, got 0")) &&
  (accepted (cfaFiles.map fun f =>
      if f.fileType == .media then FileMetadata.ofContent .media xA (.media "other") else f)
    == .error (unexpected "media digest mismatch"))

/-! ### Bitcoins sent: two ACKs on the vanilla side -/

def gX : Group := approved gN 6 sendBtcA

#guard
  (gX.parties.all (lastProcessed · == 6)) &&
  (gX.world.chain.mempool.any (·.txid == psbtO.txid))

/-! ### More of the shared calls -/

-- `inspect_fascia` of the send with the fascia the hub holds
def fasciaS : Fascia :=
  match (((hubOf gS1).operation? 3).bind fun op => op.files.find? (·.fileType == .fascia)) with
  | some ⟨_, _, _, .fascia f⟩ => f
  | _ => default

#guard
  -- `sync` of a multisig wallet, which does not ask the hub
  (out gU 3 (fun o => sync o) == .ok ()) &&
  -- C deletes the receive it failed
  (out gR3 2 (fun _ => deleteTransfers (some recvC.batchTransferIdx)) == .ok true) &&
  (((gS1.party 1).inspectFascia (.ok psbtS) "op.fascia" (.file 2000 (some fasciaS) false)
    (detailsS.map (·.entropy.toUInt64)) 4096 4).isOk)

/-! ### Each wallet keeps its own files -/

-- A executed the send when its ACK approved it and holds its consignment; B holds none until
-- its sync executes the send
#guard
  (((gS3.world.filesOf (gS3.party 0).walletDir).sentConsignments psbtS.txid).length == 1) &&
  ((gS3.world.filesOf (gS3.party 1).walletDir).sentConsignments psbtS.txid).isEmpty &&
  (((gS4.world.filesOf (gS4.party 1).walletDir).sentConsignments psbtS.txid).length == 1)

/-! ### A recipient's NACK of a send the hub holds as accepted -/

/-- The world with every proxy keeping a released transaction an hour only. -/
def shortGrace (w : World) : World :=
  { w with proxies := w.proxies.map fun (u, s) =>
      (u, s.configure fun c => { c with retentionGraceSecs := 3600 }) }
/-- Bob refuses the send: its sender proxy's retention grace is too short. -/
def bobNack : Wallet × World × List (Nat × RefreshedTransfer) :=
  (bobR.1.refresh (shortGrace gS4.world) TransferScenario.bobO).toOption.get!
/-- The hub holding A's acceptance of the send. -/
def acceptedHub : Hub :=
  match (hubOf gS4).setTransferStatus (.cosigner xA) 2 true gS4.world.now with
  | .ok (_, h) => h
  | .error _ => default
def gK : Group := { gS4 with world := bobNack.2.1.withHub hubUrl acceptedHub }
/-- What a refresh of wallet `i` reports for batch 2. -/
def report2 (g : Group) (i : Nat) : Result (Option RefreshedTransfer) :=
  (out g i fun o => refresh o).map (·.lookup 2)

#guard
  (bobNack.2.2.lookup 1 == some ⟨some .failed, none⟩) &&
  -- a cosigner reads the NACK, the hub refuses its failure: the send waits, the NACK not kept
  ([0, 1, 2].all fun i => report2 gK i == .ok (some ⟨none, some (.multisigUnexpectedData
    "hub reports accepted=true but recipient sent a NACK")⟩)) &&
  ((((step gK 1 fun o => refresh o).party 1).db.transfersOfBatch 2).map (·.ack) == [none]) &&
  -- the watch-only user registers no decision: it fails the send
  (report2 gK 3 == .ok (some ⟨some .failed, none⟩))

/-! ### A hub that stops answering in the middle of an init -/

/-- The group's hub giving no answer on `routes`. -/
def silent (g : Group) (routes : List String) : Group :=
  { g with world := g.world.withHub hubUrl { hubOf g with unanswered := routes } }
def utxos2 (o : Online) : WalletM InitOperationResult := createUtxosInit o false (some 2)
/-- A's init: the hub hands out the begin's addresses, then gives no answer to the post. -/
def gH1 : Group := step (silent gN ["postoperation"]) 0 utxos2

#guard
  (out (silent gN ["postoperation"]) 0 utxos2 == .error (hubUnreachable hubUrl "postoperation")) &&
  -- the addresses the begin took stay taken; no operation is posted
  ((hubOf gH1).nextExternal == (hubOf (step gN 0 utxos2)).nextExternal) &&
  ((hubOf gH1).nextExternal > (hubOf gN).nextExternal) &&
  ((hubOf gH1).operations == (hubOf gN).operations) &&
  -- answering again, the hub hands out the addresses after them
  (match (out (silent gH1 []) 0 utxos2) with
    | .ok r =>
      r.psbt.tx.outputs.any (·.script == (gN.party 0).coloredScript (hubOf gH1).nextExternal)
    | .error _ => false) &&
  -- a hub answering the sync but no address request: nothing is taken
  (out (silent gN ["bumpaddressindices"]) 0 utxos2
    == .error (hubUnreachable hubUrl "bumpaddressindices")) &&
  ((hubOf (step (silent gN ["bumpaddressindices"]) 0 utxos2)).nextExternal
    == (hubOf gN).nextExternal)

/-! ### A legacy transfer while the hub does not answer -/

/-- The watch-only user's send as a legacy transfer, the hub answering no transfer status. -/
def gLeg : Group :=
  let w := gS4.party 3
  let db := { w.db with batchTransfers := w.db.batchTransfers.map fun b =>
    if b.idx == 2 then { b with operationSecretKey := none } else b }
  { silent gS4 ["transferstatus"] with parties := gS4.parties.set 3 { w with db } }

-- the hub's failure status is asked first: its error stops the transfer's refresh; answering, the
-- hub holds no failure and the legacy transfer fails
#guard report2 gLeg 3 == .ok (some ⟨none, some (hubUnreachable hubUrl "transferstatus")⟩) &&
  report2 { gLeg with world := (silent gS4 []).world } 3 == .ok (some ⟨some .failed, none⟩)

end Group

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.Multisig
