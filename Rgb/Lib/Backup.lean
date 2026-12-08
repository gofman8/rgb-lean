import Rgb.Lib.Db
import Rgb.Lib.Keys
import Rgb.Ops.Container

/-!
# rgb-lib wallet directories and backups

The file system the wallets keep their directories in, the directory lock and the wallet
manifest (`wallet/core.rs`); `backup`, `backup_info` and `restore_backup` (`wallet/backup.rs`).

A backup file is a zip archive of two files: `backup.pub_data`, the public data
(scrypt parameters, salt, nonce prefix, version) as JSON, and `backup.enc`, the
encrypted zip of the wallet directory. The key is scrypt of the password with the
salt. The cipher is XChaCha20-Poly1305 over chunks of 239 plaintext bytes; chunk
`i` is sealed with a 24-byte nonce made of the 19-byte nonce prefix, `i` as a
big-endian `u32` and a last-chunk flag. The model keeps the chunks and nonces
exactly and makes the cipher symbolic: a sealed chunk opens only with the key and
nonce it was sealed with, so a wrong password fails with `wrongPassword`.

The file system is a map from absolute paths to nodes, with the wallet directories whose
lock an open wallet instance holds. A database file holds either the `backup_info` row as
text (this module's backups of a directory) or the index of a wallet snapshot
(`Lib.Lifecycle`).
-/

namespace Rgb.Lib.Backup

/-! ## Constants and names -/

/-- Plaintext bytes of a full chunk (`BACKUP_BUFFER_LEN_ENCRYPT`). -/
def chunkPlain : Nat := 239
/-- Bytes of the Poly1305 tag of each chunk. -/
def tagLength : Nat := 16
/-- Sealed bytes of a full chunk (`BACKUP_BUFFER_LEN_DECRYPT`). -/
def chunkSealed : Nat := chunkPlain + tagLength
/-- Characters of the random alphanumeric salt. -/
def saltLength : Nat := 24
/-- Highest chunk position (`u32::MAX`). -/
def maxPosition : Nat := 4294967295

/-- Encrypted wallet archive inside a backup. -/
def encFile : String := "backup.enc"
/-- Public data inside a backup. -/
def pubDataFile : String := "backup.pub_data"
/-- Decrypted wallet archive in the temporary directory. -/
def zipFile : String := "backup.zip"
/-- Wallet database file (`rgb_lib_db`). -/
def dbFile : String := "rgb_lib_db"
/-- Temporary directory the model uses where rgb-lib makes a random one. -/
def tempDir : String := ".tmp"
/-- Text of the `io` error for a missing file (`ErrorKind::NotFound`). -/
def notFound : String := "No such file or directory (os error 2)"
/-- Texts of the `io` errors for a directory opened as a file, a file used as a directory and
a directory made where a file is. -/
def isADirectory : String := "Is a directory (os error 21)"
def notADirectory : String := "Not a directory (os error 20)"
def fileExists : String := "File exists (os error 17)"
/-- Text of the `io` error for text that is not UTF-8 (`ErrorKind::InvalidData`). -/
def notUtf8 : String := "stream did not contain valid UTF-8"
/-- Model text of the `internal` error for public data that is not JSON (serde's text). -/
def notJson : String := "backup.pub_data is not valid JSON"
/-- Model text of the `internal` error for a nonce shorter than 19 bytes (rgb-lib panics). -/
def shortNonce : String := "backup nonce shorter than 19 bytes"

/-! ## Key derivation -/

/-- scrypt parameters (`ScryptParams`); the defaults are the only ones rgb-lib uses. -/
structure ScryptParams where
  logN : Nat := scryptLogN
  r : Nat := scryptR
  p : Nat := scryptP
  len : Nat := backupKeyLength
  deriving DecidableEq, Repr, Inhabited

/-- `Params::new_with_output_len`: `len` in 10..64, `r` and `p` positive, `log_n` below
64, `r * 128 * 2^log_n` within 64 bits and `r * p` below 2^30. -/
def ScryptParams.check (sp : ScryptParams) : Result Unit :=
  if 10 ≤ sp.len ∧ sp.len ≤ 64 ∧ 0 < sp.r ∧ 0 < sp.p ∧ sp.logN < 64 ∧
      sp.r * 128 * 2 ^ sp.logN < 2 ^ 64 ∧ sp.r * sp.p < 2 ^ 30 then .ok ()
  else .error (.internal "invalid params invalid scrypt parameters")

/-- Public data of a backup (`BackupPubData`). -/
structure PubData where
  scryptParams : ScryptParams := {}
  salt : String
  nonce : String
  version : Nat := backupVersion
  deriving DecidableEq, Repr, Inhabited

/-- Content of `backup.pub_data`: JSON of the public data, or text that is not. -/
inductive PubDataText where
  | json (d : PubData)
  | other (text : String)
  deriving DecidableEq, Repr, Inhabited

/-- Key of a password (`get_cypher_secrets`): scrypt with the salt, symbolic. The salt is
taken as well-formed, as rgb-lib writes it. `len` is only checked: scrypt fills the 32-byte
key buffer whatever length the parameters name. -/
def deriveKey (password : String) (d : PubData) : Result Digest := do
  d.scryptParams.check
  let sp := d.scryptParams
  return Digest.of "scrypt" [encode password, encode d.salt, encode sp.logN, encode sp.r,
    encode sp.p]

/-- Nonce prefix: the first 19 bytes of the nonce text (`BackupPubData::nonce`). -/
def PubData.noncePrefix? (d : PubData) : Option Bytes :=
  let b := Bytes.ofString d.nonce
  if b.length < backupNonceLength then none else some (b.take backupNonceLength)

/-! ## Chunked encryption -/

/-- Big-endian bytes of `n` in `width` bytes. -/
def be (n width : Nat) : Bytes := (Bytes.le n width).reverse

/-- Nonce of a chunk (`stream_be32_nonce`): the prefix, the position as a big-endian
`u32` and the last-chunk flag. -/
def chunkNonce (pfx : Bytes) (position : Nat) (last : Bool) : Bytes :=
  pfx ++ be position 4 ++ [if last then 1 else 0]

/-- A chunk sealed with XChaCha20-Poly1305 (symbolic): the key and nonce it was sealed
with, and its plaintext. -/
structure SealedChunk where
  key : Digest
  nonce : Bytes
  plain : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- Sealed length: the plaintext and the tag. -/
def SealedChunk.length (c : SealedChunk) : Nat := c.plain.length + tagLength

/-- The plaintext, only for the key and nonce the chunk was sealed with. -/
def SealedChunk.open? (c : SealedChunk) (key : Digest) (nonce : Bytes) : Option Bytes :=
  if c.key == key && c.nonce == nonce then some c.plain else none

/-- Chunks of the plaintext; the last one is shorter, and empty for a multiple of 239. -/
def chunks (plain : Bytes) : List Bytes := go (plain.length / chunkPlain + 1) plain
where
  go : Nat → Bytes → List Bytes
    | 0, b => [b]
    | fuel + 1, b =>
      if b.length < chunkPlain then [b] else b.take chunkPlain :: go fuel (b.drop chunkPlain)

/-- Encrypt (`encrypt_file`): chunk `i` sealed at position `i`, the last one flagged. -/
def encrypt (key : Digest) (pfx : Bytes) (plain : Bytes) : Result (List SealedChunk) :=
  let cs := chunks plain
  if cs.length > maxPosition + 1 then .error (.internal "backup file too large")
  else .ok (cs.zipIdx.map fun (c, i) => ⟨key, chunkNonce pfx i (i + 1 == cs.length), c⟩)

/-- Decrypt (`decrypt_file`), reading 255-byte blocks: a full block is a non-last chunk, a
shorter one the last. A stream cut at a block boundary ends without any last chunk
checked, and data after a short block is ignored. -/
def decrypt (key : Digest) (pfx : Bytes) (stream : List SealedChunk) : Result Bytes :=
  go 0 stream
where
  go (pos : Nat) : List SealedChunk → Result Bytes
    | [] => .ok []
    | c :: rest =>
      if c.length == chunkSealed then
        if pos == maxPosition then .error (.internal "backup file too large") else
        match c.open? key (chunkNonce pfx pos false) with
        | none => .error .wrongPassword
        | some b => (go (pos + 1) rest).map (b ++ ·)
      else
        match c.open? key (chunkNonce pfx pos true) with
        | none => .error .wrongPassword
        | some b => .ok b

/-! ## Archives -/

/-- An entry of a zip archive: a directory (its name ends in `/`) or a file. -/
structure Entry where
  name : String
  /-- File content; `none` for a directory. -/
  content : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- One line of the archive text the model encrypts. -/
def Entry.render (e : Entry) : String :=
  match e.content with
  | none => "D " ++ Hex.ofBytes (Bytes.ofString e.name)
  | some c => "F " ++ Hex.ofBytes (Bytes.ofString e.name) ++ " " ++ Hex.ofBytes (Bytes.ofString c)

/-- Bytes of a zip archive (the model's text form). -/
def zipBytes (es : List Entry) : Bytes :=
  Bytes.ofString ("ZIP\n" ++ "\n".intercalate (es.map (·.render)))

private def textOfHex? (h : String) : Option String :=
  (Hex.toBytes? h).bind fun b => String.fromUTF8? ⟨b.toArray⟩

/-- An entry of one line of archive text. -/
def Entry.parse? (l : String) : Option Entry :=
  match l.splitOn " " with
  | ["D", n] => (textOfHex? n).map fun name => { name }
  | ["F", n, c] => do
    let name ← textOfHex? n
    let content ← textOfHex? c
    return { name, content := some content }
  | _ => none

/-- Entries of zip archive bytes; `none` when the bytes are not an archive. -/
def unzipBytes? (b : Bytes) : Option (List Entry) := do
  let text ← String.fromUTF8? ⟨b.toArray⟩
  match (text.splitOn "\n").filter (· ≠ "") with
  | "ZIP" :: lines => lines.mapM Entry.parse?
  | _ => none

/-- Path an entry extracts to (`enclosed_name`), with `/` and `\` as separators; `none`
(the entry is skipped) for a name holding NUL or climbing above the target. -/
def enclosedName? (name : String) : Option String :=
  if name.contains (Char.ofNat 0) then none else
  let parts := (name.toList.splitOnP fun c => c == '/' || c == '\\').map String.ofList
  let step (acc : Option (List String)) (p : String) : Option (List String) := acc.bind fun st =>
    if p == "" || p == "." then some st
    else if p == ".." then (if st.isEmpty then none else some st.dropLast)
    else some (st ++ [p])
  (parts.foldl step (some [])).map ("/".intercalate ·)

/-! ## Model file system -/

/-- A node of the model file system. -/
inductive Node where
  | dir
  | file (content : String)
  /-- A backup file: a zip of `backup.enc` and `backup.pub_data`, either may miss. -/
  | backup (enc : Option (List SealedChunk)) (pubData : Option PubDataText)
  /-- An RGB container file of `size` bytes. -/
  | rgb (f : ContainerFile) (size : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Nodes by absolute path, written without a trailing `/`, and the wallet directories whose
`wallet.lock` an open wallet instance holds (`File::try_lock`). -/
structure Fs where
  nodes : OrdMap String Node := {}
  locks : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- A path without its trailing `/` (the root stays `/`). -/
def norm (p : String) : String :=
  let cs := p.toList
  if cs.length > 1 && cs.getLast? == some '/' then String.ofList cs.dropLast else p

/-- `dir` joined with `name` (`Path::join`): an absolute `name` replaces `dir`; a separator goes
between them unless `dir` is empty or ends with one. -/
def join (dir name : String) : String :=
  if name.startsWith "/" then name
  else if dir.isEmpty || dir.endsWith "/" then dir ++ name
  else dir ++ "/" ++ name

/-- Parent of a path (`Path::parent`): `none` for the root and the empty path. -/
def parent? (p : String) : Option String :=
  let cs := (norm p).toList
  if cs.isEmpty || cs == ['/'] then none else
  match (cs.reverse.dropWhile (· ≠ '/')).reverse with
  | [] => some ""
  | ['/'] => some "/"
  | d => some (String.ofList d.dropLast)

/-- Last component of a path. -/
def baseName (p : String) : String := (((norm p).splitOn "/").getLast?).getD ""

/-- The directories above a path, nearest first. -/
def ancestors (p : String) : List String := go p.length (parent? p)
where
  go : Nat → Option String → List String
    | 0, _ | _, none => []
    | n + 1, some d => if d == "" then [] else d :: go n (parent? d)

namespace Fs

/-- The node at a path. -/
def get? (fs : Fs) (p : String) : Option Node := fs.nodes.find? (norm p)
/-- Whether a path exists (`Path::exists`). -/
def exists_ (fs : Fs) (p : String) : Bool := fs.nodes.contains (norm p)

/-- Create a directory and its missing ancestors (`create_dir_all`). -/
def mkdirAll (fs : Fs) (p : String) : Fs :=
  let rec up : Nat → String → List String
    | 0, _ => []
    | n + 1, q => q :: ((parent? q).filter (· ≠ "")).elim [] (up n)
  (up (p.length + 1) (norm p)).foldl
    (fun fs d => if fs.exists_ d then fs else { fs with nodes := fs.nodes.insert d .dir }) fs

/-- Write a node, creating the parent directories. -/
def write (fs : Fs) (p : String) (n : Node) : Fs :=
  let fs := match parent? p with
    | some d => if d == "" then fs else fs.mkdirAll d
    | none => fs
  { fs with nodes := fs.nodes.insert (norm p) n }

/-- Nodes strictly below a directory, by path. -/
def below (fs : Fs) (dir : String) : List (String × Node) :=
  let pre := if norm dir == "/" then "/" else norm dir ++ "/"
  fs.nodes.toList.filter fun (q, _) => q.startsWith pre

/-- Whether a path is a directory. -/
def isDir (fs : Fs) (p : String) : Bool := fs.get? p == some .dir
/-- Whether a path is a file. -/
def isFile (fs : Fs) (p : String) : Bool := fs.exists_ p && !fs.isDir p

/-- Names of the entries of a directory (`read_dir`). -/
def children (fs : Fs) (dir : String) : List String :=
  fs.nodes.keys.filterMap fun q => if parent? q == some (norm dir) then some (baseName q) else none

/-- Remove a path and everything below it (`remove_file`, `remove_dir_all`). -/
def remove (fs : Fs) (p : String) : Fs :=
  { fs with nodes := fs.nodes.filter fun q _ => q != norm p && !q.startsWith (norm p ++ "/") }

/-- Move a path and everything below it (`rename`). -/
def move (fs : Fs) (src dst : String) : Fs :=
  let s := norm src
  let moved := fs.nodes.toList.filterMap fun (q, n) =>
    if q == s then some (norm dst, n)
    else if q.startsWith (s ++ "/") then some (norm dst ++ (q.drop s.length).toString, n)
    else none
  let fs := fs.remove src
  { fs with nodes := moved.foldl (fun m (q, n) => m.insert q n) fs.nodes }

/-- `create_dir_all`: a file at the path is `File exists`, a file above it `Not a directory`. -/
def createDirAll (fs : Fs) (p : String) : Except String Fs :=
  if fs.isFile p then .error fileExists
  else if (ancestors p).any fs.isFile then .error notADirectory
  else .ok (fs.mkdirAll p)

/-- Open a file to write (`OpenOptions` with `create`): a directory there is `Is a directory`, a
file above it `Not a directory`, a missing parent `No such file or directory`. -/
def openFile (fs : Fs) (p : String) : Except String Unit :=
  if fs.isDir p then .error isADirectory
  else if (ancestors p).any fs.isFile then .error notADirectory
  else if (parent? p).any fun d => d != "" && !fs.isDir d then .error notFound
  else .ok ()

/-- Text of a file (`read_to_string`): `none` when it is missing; a directory is `Is a
directory`, a backup file or an RGB file is not UTF-8. -/
def readText (fs : Fs) (p : String) : Except String (Option String) :=
  match fs.get? p with
  | none => .ok none
  | some .dir => .error isADirectory
  | some (.file t) => .ok (some t)
  | some (.backup _ _) | some (.rgb _ _) => .error notUtf8

/-- Create a file if missing and keep an existing one (the lock file, a log). -/
def touch (fs : Fs) (p : String) : Except String Fs := do
  fs.openFile p
  return if fs.exists_ p then fs else { fs with nodes := fs.nodes.insert (norm p) (.file "") }

/-- Create or truncate a file and write `content` (`File::create`). -/
def createFile (fs : Fs) (p content : String) : Except String Fs := do
  fs.openFile p
  return { fs with nodes := fs.nodes.insert (norm p) (.file content) }

end Fs

/-- A step on the file system: what it writes stays when it fails afterwards. -/
abbrev FsM := ExceptT Error (StateM Fs)

namespace FsM

/-- A file operation as a step; its failure is an `io` error with the operating system's text. -/
def io (f : Fs → Except String Fs) : FsM Unit := do
  match f (← get) with
  | .ok fs => set fs
  | .error t => throw (.io t)

/-- Text of a file as a step (`Fs.readText`). -/
def readText (p : String) : FsM (Option String) := do
  match (← get).readText p with
  | .ok t => pure t
  | .error t => throw (.io t)

/-- A result as a step. -/
def ofResult {α : Type} : Result α → FsM α
  | .ok a => pure a
  | .error e => throw e

/-- The step's result, as a value. -/
def attempt {α : Type} (x : FsM α) : FsM (Result α) :=
  tryCatch (Except.ok <$> x) fun e => pure (.error e)

/-- Run a step on a file system: its result and the file system after it. -/
def exec {α : Type} (x : FsM α) (fs : Fs) : Result α × Fs :=
  Id.run (StateT.run (ExceptT.run x) fs)

end FsM

/-! ## The wallet manifest -/

/-- Name of a network in the manifest (serde's name of `BitcoinNetwork`). -/
def networkName : BitcoinNetwork → String
  | .mainnet => "Mainnet" | .testnet => "Testnet" | .testnet4 => "Testnet4"
  | .signet => "Signet" | .regtest => "Regtest" | .signetCustom => "SignetCustom"

/-- The settings a wallet was created with, kept in its directory so that `load` needs only
the data directory and the fingerprint (`WalletManifest`); never the mnemonic. -/
structure Manifest where
  version : Nat := walletManifestVersion
  bitcoinNetwork : BitcoinNetwork
  databaseType : DatabaseType := .sqlite
  maxAllocationsPerUtxo : Nat
  supportedSchemas : List AssetSchema
  allowRecklessSchemas : Bool := false
  addressReuseVanilla : Bool := false
  addressReuseColoredAuto : Bool := false
  accountXpubVanilla : String
  accountXpubColored : String
  vanillaKeychain : Nat
  masterFingerprint : String
  witnessVersion : WitnessVersion
  deriving DecidableEq, Repr, Inhabited

namespace Manifest

/-- `WalletManifest::new`. -/
def ofSettings (data : WalletData) (keys : SinglesigKeys) : Manifest :=
  { bitcoinNetwork := data.bitcoinNetwork
    databaseType := data.databaseType
    maxAllocationsPerUtxo := data.maxAllocationsPerUtxo
    supportedSchemas := data.supportedSchemas
    allowRecklessSchemas := data.allowRecklessSchemas
    addressReuseVanilla := data.addressReuseVanilla
    addressReuseColoredAuto := data.addressReuseColoredAuto
    accountXpubVanilla := keys.accountXpubVanilla
    accountXpubColored := keys.accountXpubColored
    vanillaKeychain := keys.vanillaKeychain
    masterFingerprint := keys.masterFingerprint
    witnessVersion := keys.witnessVersion }

/-- `into_parts`: the settings, with the data directory and the mnemonic given. -/
def toSettings (m : Manifest) (dataDir : String) (mnemonic : Option String) :
    WalletData × SinglesigKeys :=
  let data : WalletData :=
    { dataDir
      bitcoinNetwork := m.bitcoinNetwork
      databaseType := m.databaseType
      maxAllocationsPerUtxo := m.maxAllocationsPerUtxo
      supportedSchemas := m.supportedSchemas
      allowRecklessSchemas := m.allowRecklessSchemas
      addressReuseVanilla := m.addressReuseVanilla
      addressReuseColoredAuto := m.addressReuseColoredAuto }
  let keys : SinglesigKeys :=
    { accountXpubVanilla := m.accountXpubVanilla
      accountXpubColored := m.accountXpubColored
      vanillaKeychain := m.vanillaKeychain
      masterFingerprint := m.masterFingerprint
      mnemonic
      witnessVersion := m.witnessVersion }
  (data, keys)

/-- The file's text: one `key=value` line per field in rgb-lib's order, the model's form of
the JSON object rgb-lib writes. -/
def render (m : Manifest) : String :=
  "\n".intercalate [s!"version={m.version}", s!"bitcoin_network={networkName m.bitcoinNetwork}",
    s!"database_type={m.databaseType.name}",
    s!"max_allocations_per_utxo={m.maxAllocationsPerUtxo}",
    s!"supported_schemas={",".intercalate (m.supportedSchemas.map (·.name))}",
    s!"allow_reckless_schemas={m.allowRecklessSchemas}",
    s!"address_reuse_vanilla={m.addressReuseVanilla}",
    s!"address_reuse_colored_auto={m.addressReuseColoredAuto}",
    s!"account_xpub_vanilla={m.accountXpubVanilla}",
    s!"account_xpub_colored={m.accountXpubColored}", s!"vanilla_keychain={m.vanillaKeychain}",
    s!"master_fingerprint={m.masterFingerprint}", s!"witness_version={m.witnessVersion.name}"]

/-- serde_json's text for a file that is not a JSON object. -/
def notObject : String := "expected value at line 1 column 1"

/-- The fields of manifest text; `none` when a line is not `key=value`. -/
def fields? (text : String) : Option (List (String × String)) :=
  ((text.splitOn "\n").filter (· ≠ "")).mapM fun l =>
    match l.splitOn "=" with
    | k :: v :: rest => if k == "" then none else some (k, "=".intercalate (v :: rest))
    | _ => none

/-- A field as `parse` reads it; a missing or unreadable one is serde's error. -/
def field {α : Type} (fs : List (String × String)) (k : String) (parse : String → Option α) :
    Result α :=
  match fs.lookup k with
  | none => .error (.internal s!"missing field `{k}`")
  | some v => match parse v with
    | some a => .ok a
    | none => .error (.internal s!"invalid value for field `{k}`")

/-- A boolean field serde reads as `false` when missing (`#[serde(default)]`). -/
def flag (fs : List (String × String)) (k : String) : Result Bool :=
  if (fs.lookup k).isNone then .ok false else
  field fs k fun v => if v == "true" then some true else if v == "false" then some false else none

/-- A number of at most `max`. -/
def number (max : Nat) (v : String) : Option Nat := v.toNat?.filter (· ≤ max)

/-- `WalletManifest::read` of the file's text: the version alone first, so that an unsupported
manifest reports it, then every field. -/
def read (text : String) : Result Manifest := do
  let some fs := fields? text | throw (.internal notObject)
  let version ← field fs "version" (number Bound.u8)
  if version != walletManifestVersion then
    throw (.unsupportedWalletManifestVersion (toString version))
  let networks : List BitcoinNetwork :=
    [.mainnet, .testnet, .testnet4, .signet, .regtest, .signetCustom]
  let bitcoinNetwork ← field fs "bitcoin_network" fun v => networks.find? (networkName · == v)
  let databaseType ← field fs "database_type" fun v => [DatabaseType.sqlite].find? (·.name == v)
  let maxAllocationsPerUtxo ← field fs "max_allocations_per_utxo" (number Bound.u32)
  let supportedSchemas ← field fs "supported_schemas" fun v =>
    if v == "" then some [] else (v.splitOn ",").mapM fun n => AssetSchema.all.find? (·.name == n)
  let allowRecklessSchemas ← flag fs "allow_reckless_schemas"
  let addressReuseVanilla ← flag fs "address_reuse_vanilla"
  let addressReuseColoredAuto ← flag fs "address_reuse_colored_auto"
  let accountXpubVanilla ← field fs "account_xpub_vanilla" some
  let accountXpubColored ← field fs "account_xpub_colored" some
  let vanillaKeychain ← field fs "vanilla_keychain" (number Bound.u8)
  let masterFingerprint ← field fs "master_fingerprint" some
  let witnessVersion ← field fs "witness_version" fun v =>
    [WitnessVersion.segwitV0, .taproot].find? (·.name == v)
  return { version, bitcoinNetwork, databaseType, maxAllocationsPerUtxo, supportedSchemas,
           allowRecklessSchemas, addressReuseVanilla, addressReuseColoredAuto,
           accountXpubVanilla, accountXpubColored, vanillaKeychain, masterFingerprint,
           witnessVersion }

/-- The fingerprint a manifest names, the only field a restore reads (`ManifestFingerprint`). -/
def fingerprintOf (text : String) : Result String := do
  let some fs := fields? text | throw (.internal notObject)
  field fs "master_fingerprint" some

/-- `check_settings_unchanged` against the manifest the wallet was created with: the network,
then the settings fixed at creation, a root cause ahead of what it derives (a witness version
also changes the xpubs). The texts are Rust's `Debug` of each value. -/
def checkSettings (created requested : Manifest) : Result Unit := do
  if created.bitcoinNetwork != requested.bitcoinNetwork then throw .bitcoinNetworkMismatch
  let q (s : String) : String := "\"" ++ s ++ "\""
  let fixed : List (String × String × String) :=
    [("master_fingerprint", q created.masterFingerprint, q requested.masterFingerprint),
     ("witness_version", created.witnessVersion.name, requested.witnessVersion.name),
     ("vanilla_keychain", toString created.vanillaKeychain, toString requested.vanillaKeychain),
     ("account_xpub_colored", q created.accountXpubColored, q requested.accountXpubColored),
     ("account_xpub_vanilla", q created.accountXpubVanilla, q requested.accountXpubVanilla),
     ("address_reuse_vanilla", toString created.addressReuseVanilla,
       toString requested.addressReuseVanilla),
     ("address_reuse_colored_auto", toString created.addressReuseColoredAuto,
       toString requested.addressReuseColoredAuto)]
  for (setting, expected, provided) in fixed do
    if expected != provided then throw (.walletSettingMismatch setting expected provided)

end Manifest

/-! ## The directory lock -/

/-- A fingerprint names one directory: a single normal path component, equal to itself. -/
def isDirName (fp : String) : Bool := fp != "" && fp != "." && fp != ".." && !fp.contains '/'

/-- `lock_wallet_dir_for_restore`: the wallet directory below the data directory, made when
`create`, else required. Its lock file is created if missing and never removed; holding the
lock (`Fs.locks`) is the caller's, which rgb-lib keeps for the wallet's lifetime. -/
def lockForRestore (dataDir fingerprint : String) (create : Bool) : FsM String := do
  if !isDirName fingerprint then throw .invalidFingerprint
  if !(← get).exists_ dataDir then throw .inexistentDataDir
  let dir := join (norm dataDir) fingerprint
  if create then FsM.io (·.createDirAll dir)
  else if !(← get).exists_ dir then
    throw (.inexistentWalletManifest (join dir walletManifestFile))
  FsM.io (·.touch (join dir walletLockFile))
  if (← get).locks.contains dir then throw (.walletAlreadyOpen dir)
  return dir

/-- `lock_wallet_dir`: as `lockForRestore`, and a directory holding the marker of an interrupted
restore is refused. -/
def lockWalletDir (dataDir fingerprint : String) (create : Bool) : FsM String := do
  let dir ← lockForRestore dataDir fingerprint create
  if (← get).exists_ (join dir walletRestoreMarker) then throw (.walletRestoreIncomplete dir)
  return dir

/-! ## The `backup_info` row -/

/-- `backup_info()`: a backup is required when the row exists and the last operation is
later than the last backup. -/
def required : Option DbBackupInfo → Bool
  | none => false
  | some i => i.lastOperationTimestamp > i.lastBackupTimestamp

/-- `update_backup_info_with_op_idx`: a backup sets the backup time, any other change
the operation time; without an operation index the stored one stays. -/
def update (row : Option DbBackupInfo) (doingBackup : Bool) (now : Nat)
    (opIdx : Option Nat := none) : DbBackupInfo :=
  let r := row.getD {}
  let r := if doingBackup then { r with lastBackupTimestamp := now }
    else { r with lastOperationTimestamp := now }
  match opIdx with
  | some i => { r with lastProcessedOperationIdx := some i }
  | none => r

/-- The row as the model writes it in the database file. -/
def renderInfo (i : DbBackupInfo) : String :=
  let idx := match i.lastProcessedOperationIdx with
    | some n => toString n
    | none => "-"
  s!"backup_info {i.lastBackupTimestamp} {i.lastOperationTimestamp} {idx}"

/-- The row of database file text; `none` for a database without it. -/
def parseInfo? (s : String) : Option DbBackupInfo :=
  match s.splitOn " " with
  | ["backup_info", b, o, idx] => do
    let lastBackupTimestamp ← b.toNat?
    let lastOperationTimestamp ← o.toNat?
    let lastProcessedOperationIdx ← if idx == "-" then some none else idx.toNat?.map some
    return { lastBackupTimestamp, lastOperationTimestamp, lastProcessedOperationIdx }
  | _ => none

/-- The `backup_info` row of a wallet directory. -/
def readInfo (fs : Fs) (walletDir : String) : Option DbBackupInfo :=
  match fs.get? (join walletDir dbFile) with
  | some (.file t) => parseInfo? t
  | _ => none

/-- Write the `backup_info` row of a wallet directory. -/
def writeInfo (fs : Fs) (walletDir : String) (i : DbBackupInfo) : Fs :=
  fs.write (join walletDir dbFile) (.file (renderInfo i))

/-- `backup_info()` of a wallet directory. -/
def backupRequired (fs : Fs) (walletDir : String) : Bool := required (readInfo fs walletDir)

/-- Record a state change in a wallet directory (`update_backup_info(false)`). -/
def recordOperation (fs : Fs) (walletDir : String) (now : Nat) (opIdx : Option Nat := none) : Fs :=
  writeInfo fs walletDir (update (readInfo fs walletDir) false now opIdx)

/-! ## `backup` -/

/-- Entries of a wallet directory archive (`zip_dir` keeping the directory's name): the
directory first, then what is below it in path order, without the log files, the top-level
lock file and restore marker (ASCII case ignored), the retired RGB store and the binary backup
and RGB files, which the model's text entries cannot hold. -/
def zipDir (fs : Fs) (walletDir : String) : List Entry :=
  let base := baseName walletDir
  let dirLen := (norm walletDir).length
  let rel (q : String) : String := base ++ String.ofList (q.toList.drop dirLen)
  let runtime (q : String) : Bool := parent? q == some (norm walletDir) &&
    [walletLockFile, walletRestoreMarker].contains (baseName q).toLower
  let entry : String × Node → Option Entry
    | (q, .dir) => some { name := rel q ++ "/" }
    | (q, .file c) =>
      if baseName q == logFile || runtime q then none else some { name := rel q, content := some c }
    | (_, .backup _ _) | (_, .rgb _ _) => none
  let kept := (fs.below walletDir).filter fun (q, _) =>
    !(((rel q).splitOn "/").contains rgbRuntimeDeletingDir)
  if base == rgbRuntimeDeletingDir then [] else { name := base ++ "/" } :: kept.filterMap entry

/-- `backup_raw`: the archive of the wallet directory, encrypted to `backupPath`. `salt` and
`nonce` stand for the random alphanumeric characters rgb-lib draws; a missing wallet directory
is walkdir's error. -/
def backupRaw (fs : Fs) (walletDir backupPath password : String) (salt nonce : String)
    (scryptParams : ScryptParams := {}) : Result Fs := do
  if fs.exists_ backupPath then throw (.fileAlreadyExists backupPath)
  let some dir := parent? backupPath | throw (.io "provided file path has no parent")
  let fs := if dir == "" then fs else fs.mkdirAll dir
  if !fs.isDir walletDir then throw (.io s!"IO error for operation on {walletDir}: {notFound}")
  let pub : PubData := { scryptParams, salt, nonce }
  let key ← deriveKey password pub
  let some pfx := pub.noncePrefix? | throw (.internal shortNonce)
  let stream ← encrypt key pfx (zipBytes (zipDir fs walletDir))
  return fs.write backupPath (.backup (some stream) (some (.json pub)))

/-- `backup(backup_path, password)` of a directory whose database file holds the
`backup_info` row: the backup time is set before the archive is made, so the archive holds
it; on error it is reset. -/
def backup (fs : Fs) (walletDir backupPath password : String) (now : Nat) (salt nonce : String) :
    Result Fs :=
  backupRaw (writeInfo fs walletDir (update (readInfo fs walletDir) true now)) walletDir backupPath
    password salt nonce

/-! ## `restore_backup` -/

/-- `validate_restore_archive`: every entry is inside the directory `fp` names (after
`enclosed_name`), none is a file named as that directory, none is its lock file or restore
marker (ASCII case ignored), and a manifest at its top names `fp`. -/
def validateArchive (zipPath fp : String) (entries : List Entry) : Result Unit := do
  let invalid : Error := .invalidFilePath zipPath
  if !isDirName fp then throw invalid
  for e in entries do
    let some path := enclosedName? e.name | throw invalid
    let rel ← match path.splitOn "/" with
      | root :: rel => if root == fp then pure rel else throw invalid
      | [] => throw invalid
    if rel.isEmpty && e.content.isSome then throw invalid
    if rel.head?.any fun c => [walletLockFile, walletRestoreMarker].contains c.toLower then
      throw invalid
    if rel.length == 1 && rel.head?.any (·.toLower == walletManifestFile) then
      if (← Manifest.fingerprintOf (e.content.getD "")) != fp then throw .fingerprintMismatch

/-- `unzip` into `out`: names that climb out of it are skipped; a directory entry makes its
directory, a file entry its missing parent and the file. -/
def extract (out : String) (entries : List Entry) : FsM Unit := do
  for e in entries do
    let some rel := enclosedName? e.name | continue
    let p := join out rel
    match e.content with
    | none => FsM.io (·.createDirAll p)
    | some c =>
      if let some d := parent? p then
        if !(← get).exists_ d then FsM.io (·.createDirAll d)
      FsM.io (·.createFile p c)

/-- `cleanup_incomplete_restore`: everything but the lock file and the marker goes, then the
marker. -/
def cleanup (dir : String) : FsM Unit := modify fun fs =>
  let keep (c : String) : Bool := c == walletLockFile || c == walletRestoreMarker
  let fs := (fs.children dir).foldl (fun fs c => if keep c then fs else fs.remove (join dir c)) fs
  fs.remove (join dir walletRestoreMarker)

/-- `with_restore_dir`: the wallet directory, locked for the restore, holds nothing but its lock
file once an interrupted restore is cleaned up. Under a marker, the archive is extracted into a
staging directory inside it (`tempDir` for rgb-lib's random name) and the entries of its wallet
directory are moved in; a failure removes all but the lock file. -/
def withRestoreDir (targetDir fp : String) (entries : List Entry) : FsM Unit := do
  let walletDir := join targetDir fp
  modify fun fs =>
    if fs.exists_ walletDir then fs else { fs with nodes := fs.nodes.insert (norm walletDir) .dir }
  -- `lock_empty_restore_dir`
  let dir ← lockForRestore targetDir fp false
  if (← get).exists_ (join dir walletRestoreMarker) then cleanup dir
  if ((← get).children dir).any (· != walletLockFile) then throw (.walletDirAlreadyExists dir)
  FsM.io (·.createFile (join walletDir walletRestoreMarker) "")
  let staging := join walletDir tempDir
  let published ← FsM.attempt do
    FsM.io (·.createDirAll staging)
    extract staging entries
    let staged := join staging fp
    if !(← get).isDir staged then throw (.io notFound)
    for c in (← get).children staged do
      modify (·.move (join staged c) (join walletDir c))
    modify (·.remove staging)
  match published with
  | .error e => cleanup walletDir; throw e
  | .ok () => modify (·.remove (join walletDir walletRestoreMarker))

/-- `restore_backup` as a step: the target directory and its `restore_<unix time>` log first,
then the backup's checks; the wallet directory is named by the first entry of the decrypted
archive, which is validated before anything is extracted. -/
def restore (backupPath password targetDir : String) (nowSecs : Nat) : FsM Unit := do
  let targetDir := norm targetDir
  FsM.io (·.createDirAll targetDir)
  FsM.io (·.touch (join targetDir s!"restore_{nowSecs}"))
  let some dir := parent? backupPath | throw (.io "provided file path has no parent")
  if dir != "" then FsM.io (·.createDirAll dir)
  let some (.backup enc pubText) := (← get).get? backupPath | throw (.invalidFilePath backupPath)
  let some pubText := pubText | throw (.io notFound)
  let .json pub := pubText | throw (.internal notJson)
  if pub.version != backupVersion then throw (.unsupportedBackupVersion (toString pub.version))
  let key ← FsM.ofResult (deriveKey password pub)
  let some pfx := pub.noncePrefix? | throw (.internal shortNonce)
  let some stream := enc | throw (.io notFound)
  let plain ← FsM.ofResult (decrypt key pfx stream)
  let zipPath := join (join dir tempDir) zipFile
  let some entries := unzipBytes? plain | throw (.invalidFilePath zipPath)
  let fp := ((entries.head?.map (·.name)).getD "").replace "/" ""
  FsM.ofResult (validateArchive zipPath fp entries)
  withRestoreDir targetDir fp entries

/-- `restore_backup(backup_path, password, target_dir)`: what it wrote stays when it fails. -/
def restoreBackup (fs : Fs) (backupPath password targetDir : String) (nowSecs : Nat) :
    Fs × Result Unit :=
  let (r, fs) := (restore backupPath password targetDir nowSecs).exec fs
  (fs, r)

end Rgb.Lib.Backup
