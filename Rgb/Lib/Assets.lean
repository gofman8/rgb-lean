import Rgb.Lib.Wallet
import Rgb.Lib.NoWallet

/-!
# Asset objects and metadata

The asset object of each schema, as issuance returns it and `list_assets` lists it, with the
media of its contract terms and a UDA's token from the `media`, `token` and `token_media` rows
(`objects.rs`, `offline.rs`); `get_asset_metadata`, which reads a UDA token's embedded media and
proof of reserves from the stash when its row flags them; the media directory (`get_media_dir`).
-/

namespace Rgb.Lib

open NoWallet (RgbBridgeLocationInfo RgbRejectListInfo)

instance : Inhabited RgbBridgeLocationInfo := ⟨.evm ⟨0, ""⟩⟩

/-- An NIA asset (`AssetNIA`). -/
structure AssetNIA where
  assetId : String
  ticker : String
  name : String
  details : Option String
  precision : Nat
  issuedSupply : Nat
  timestamp : Int
  addedAt : Int
  balance : Balance
  media : Option Media
  deriving DecidableEq, Repr, Inhabited

/-- A UDA asset (`AssetUDA`): no supply, its token. -/
structure AssetUDA where
  assetId : String
  ticker : String
  name : String
  details : Option String
  precision : Nat
  timestamp : Int
  addedAt : Int
  balance : Balance
  media : Option Media
  token : Option TokenLight
  deriving DecidableEq, Repr, Inhabited

/-- A CFA asset (`AssetCFA`): no ticker. -/
structure AssetCFA where
  assetId : String
  name : String
  details : Option String
  precision : Nat
  issuedSupply : Nat
  timestamp : Int
  addedAt : Int
  balance : Balance
  media : Option Media
  deriving DecidableEq, Repr, Inhabited

/-- An IFA asset (`AssetIFA`). -/
structure AssetIFA where
  assetId : String
  ticker : String
  name : String
  details : Option String
  precision : Nat
  initialSupply : Nat
  maxSupply : Nat
  knownCirculatingSupply : Nat
  timestamp : Int
  addedAt : Int
  balance : Balance
  media : Option Media
  rejectList : Option RgbRejectListInfo
  deriving DecidableEq, Repr, Inhabited

/-- A BFA asset (`AssetBFA`). -/
structure AssetBFA where
  assetId : String
  ticker : String
  name : String
  details : Option String
  precision : Nat
  knownCirculatingSupply : Nat
  timestamp : Int
  addedAt : Int
  balance : Balance
  media : Option Media
  bridgeLocation : RgbBridgeLocationInfo
  rejectList : Option RgbRejectListInfo
  deriving DecidableEq, Repr, Inhabited

/-- The assets of each schema `list_assets` was asked for (`Assets`). -/
structure Assets where
  nia : Option (List AssetNIA) := none
  uda : Option (List AssetUDA) := none
  cfa : Option (List AssetCFA) := none
  ifa : Option (List AssetIFA) := none
  bfa : Option (List AssetBFA) := none
  deriving DecidableEq, Repr, Inhabited

/-- Whether no asset is listed. -/
def Assets.isEmpty (a : Assets) : Bool :=
  (a.nia.getD []).isEmpty && (a.uda.getD []).isEmpty && (a.cfa.getD []).isEmpty &&
    (a.ifa.getD []).isEmpty && (a.bfa.getD []).isEmpty

/-- What `get_asset_metadata` returns (rgb-lib's `Metadata`). -/
structure AssetMetadata where
  assetSchema : AssetSchema
  initialSupply : Nat
  maxSupply : Nat
  knownCirculatingSupply : Nat
  timestamp : Int
  name : String
  precision : Nat
  ticker : Option String
  details : Option String
  token : Option Token
  bridgeLocation : Option RgbBridgeLocationInfo
  rejectList : Option RgbRejectListInfo
  linkedFromContract : Option String
  linkedToContract : Option String
  deriving DecidableEq, Repr, Inhabited

/-- A bridge location as rgb-lib keeps it (`RgbBridgeLocationInfo`). -/
def bridgeLocationInfo : BridgeLocation → RgbBridgeLocationInfo
  | .evm c => .evm (NoWallet.evmContractInfo c)

/-- A reject list location as rgb-lib keeps it (`RgbRejectListInfo`). -/
def rejectListInfo : RejectListLocation → RgbRejectListInfo
  | .url u => .url u.s
  | .evm c => .evm (NoWallet.evmContractInfo c)

/-! ## Files -/

open Backup (Fs FsM)

/-- What `fs::read` reads at a path, as text whose bytes `fileBytes` gives: `none` when nothing
is there; a directory is `Is a directory`; a backup or container file reads as its node's text. -/
def readFileBytes (fs : Fs) (p : String) : Except String (Option String) :=
  match fs.get? p with
  | none => .ok none
  | some .dir => .error Backup.isADirectory
  | some (.file t) => .ok (some t)
  | some n => .ok (some (reprStr n))

/-- `hash_file`: the hex SHA-256 of a file; a missing path is `IO`, and a directory, whose reads
fail, hashes as no bytes. -/
def hashFile (fs : Fs) (p : String) : Result String :=
  match readFileBytes fs p with
  | .ok (some t) => .ok (ProxyCrypto.sha256Hex t)
  | .ok none => .error (.io Backup.notFound)
  | .error _ => .ok (ProxyCrypto.sha256Hex "")

/-- The bytes of a file's text: a char below 256 stands for a byte, any other for its UTF-8. -/
def fileBytes (text : String) : List UInt8 :=
  text.toList.flatMap fun c =>
    if c.toNat < 0x100 then [c.toNat.toUInt8] else (String.singleton c).toUTF8.toList

/-- `FileFormat::from_file(..).media_type()` for the formats the model knows, on a file's bytes:
the signatures of APNG (a PNG with `acTL` at offset 37), PNG, JPEG-LS (a JPEG signature followed
by `F7`), JPEG, GIF and PDF (an Adobe Illustrator file when `AIPrivateData` is in its first
32 MiB after the signature); else plain text when the first 16 lines of the first 64 KiB are UTF-8
with no control character but whitespace; else `application/octet-stream`. -/
def fileMediaType (text : String) : String :=
  let bytes := fileBytes text
  let at_ (off : Nat) (sig : String) : Bool := sig.toUTF8.toList.isPrefixOf (bytes.drop off)
  let holds (l : List UInt8) (sig : String) : Bool :=
    (List.range l.length).any fun i => sig.toUTF8.toList.isPrefixOf (l.drop i)
  let png := "\x89PNG\r\n\x1a\n".toList.map (·.toNat.toUInt8)
  if png.isPrefixOf bytes then
    if at_ 37 "acTL" then "image/apng" else "image/png"
  else if [0xff, 0xd8, 0xff, 0xf7].isPrefixOf bytes then "image/jls"
  else if [0xff, 0xd8, 0xff].isPrefixOf bytes then "image/jpeg"
  else if at_ 0 "GIF87a" || at_ 0 "GIF89a" then "image/gif"
  else if at_ 0 "%PDF-" then
    if holds ((bytes.drop 5).take 33554432) "AIPrivateData" then
      "application/vnd.adobe.illustrator"
    else "application/pdf"
  else
    let control (c : Char) : Bool := c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat ≤ 0x9f)
    let space (c : Char) : Bool := (9 ≤ c.toNat && c.toNat ≤ 13) || c.toNat == 0x85
    let lines := ((bytes.take 65536).splitOn 10).take 16
    let text? (l : List UInt8) : Bool := match String.fromUTF8? ⟨l.toArray⟩ with
      | some s => !s.any fun c => control c && !space c
      | none => false
    if lines.all text? then "text/plain" else "application/octet-stream"

/-- `file_details`: the attachment and media of the file at `path`, named by its digest in the
media directory `dir`, with its bytes; a missing path is `InvalidFilePath`, an unreadable one
`IO`, an empty one `EmptyFile`. -/
def fileDetails (fs : Fs) (dir path : String) : Result (Attachment × Media × String) := do
  let some bytes ← (readFileBytes fs path).mapError Error.io | throw (.invalidFilePath path)
  if bytes.isEmpty then throw (.emptyFile path)
  let a : Attachment := ⟨MediaType.ofText (fileMediaType bytes), ProxyCrypto.sha256 bytes⟩
  return (a, Media.ofAttachment dir a, bytes)

/-- Write a file through a temporary one (`atomic_write_with`): the parent is made, a file there
replaced; a directory there is `Is a directory`. -/
def writeFileAtomic (dst bytes : String) : FsM Unit :=
  FsM.io fun fs => do
    let fs ← match Backup.parent? dst with
      | some d => if d == "" then pure fs else fs.createDirAll d
      | none => pure fs
    if fs.isDir dst then throw Backup.isADirectory
    return fs.write dst (.file bytes)

/-- `fs::read` as a step: a missing file or a directory is `IO`. -/
def readFile (p : String) : FsM String := do
  match readFileBytes (← get) p with
  | .ok (some bytes) => return bytes
  | .ok none => throw (.io Backup.notFound)
  | .error e => throw (.io e)

/-- Copy a file (`fs::copy` into `atomic_write_with`). -/
def copyFile (src dst : String) : FsM Unit := do writeFileAtomic dst (← readFile src)

/-- `copy_media_file`: the file copied to its media path, unless it is that path. -/
def copyMediaFile (src : String) (m : Media) (bytes : String) : FsM Unit :=
  if src == m.filePath then pure () else writeFileAtomic m.filePath bytes

namespace Wallet

/-- `get_media_dir`. -/
def getMediaDir (w : Wallet) : String := w.mediaDir

/-- The media of an asset's contract terms, from its `media` row. -/
def assetMedia (w : Wallet) (a : DbAsset) : Option Media :=
  (a.mediaIdx.bind w.db.media?).map (Media.ofDb w.mediaDir)

/-- `get_asset_token`: the first token row of the asset, with its `token_media` rows in row
order: an attachment id sets that attachment, none the token's media. -/
def getAssetToken (w : Wallet) (assetIdx : Nat) : Option TokenLight := do
  let t ← w.db.tokens.find? (·.assetIdx == assetIdx)
  let step (acc : Option Media × List (Nat × Media)) (tm : DbTokenMedia) :
      Option Media × List (Nat × Media) :=
    match w.db.media? tm.mediaIdx, tm.attachmentId with
    | none, _ => acc
    | some m, some k => (acc.1, (acc.2.filter (·.1 != k)) ++ [(k, Media.ofDb w.mediaDir m)])
    | some m, none => (some (Media.ofDb w.mediaDir m), acc.2)
  let (media, atts) := (w.db.tokenMedias.filter (·.tokenIdx == t.idx)).foldl step (none, [])
  return { index := t.index, ticker := t.ticker, name := t.name, details := t.details
           embeddedMedia := t.embeddedMedia, media, reserves := t.reserves
           attachments := atts.mergeSort fun a b => a.1 ≤ b.1 }

/-- `AssetNIA::get_asset_details`, with the balance as of `now`. -/
def assetNia (w : Wallet) (a : DbAsset) (now : Option Nat := none) : AssetNIA :=
  { assetId := a.id, ticker := a.ticker.getD "", name := a.name, details := a.details
    precision := a.precision, issuedSupply := a.initialSupply, timestamp := a.timestamp
    addedAt := a.addedAt, balance := w.balanceOf a.id now, media := w.assetMedia a }

/-- `AssetUDA::get_asset_details` with the given token. -/
def assetUda (w : Wallet) (a : DbAsset) (token : Option TokenLight) (now : Option Nat := none) :
    AssetUDA :=
  { assetId := a.id, ticker := a.ticker.getD "", name := a.name, details := a.details
    precision := a.precision, timestamp := a.timestamp, addedAt := a.addedAt
    balance := w.balanceOf a.id now, media := w.assetMedia a, token }

/-- `AssetCFA::get_asset_details`. -/
def assetCfa (w : Wallet) (a : DbAsset) (now : Option Nat := none) : AssetCFA :=
  { assetId := a.id, name := a.name, details := a.details, precision := a.precision
    issuedSupply := a.initialSupply, timestamp := a.timestamp, addedAt := a.addedAt
    balance := w.balanceOf a.id now, media := w.assetMedia a }

/-- `AssetIFA::get_asset_details`: every IFA row has a max and a known circulating supply. -/
def assetIfa (w : Wallet) (a : DbAsset) (now : Option Nat := none) : AssetIFA :=
  { assetId := a.id, ticker := a.ticker.getD "", name := a.name, details := a.details
    precision := a.precision, initialSupply := a.initialSupply
    maxSupply := a.maxSupply.getD a.initialSupply
    knownCirculatingSupply := a.knownCirculatingSupply.getD a.initialSupply
    timestamp := a.timestamp, addedAt := a.addedAt, balance := w.balanceOf a.id now
    media := w.assetMedia a, rejectList := a.rejectList.map rejectListInfo }

/-- `AssetBFA::get_asset_details`: no known circulating supply reads as 0; every BFA row has a
bridge location. -/
def assetBfa (w : Wallet) (a : DbAsset) (now : Option Nat := none) : AssetBFA :=
  { assetId := a.id, ticker := a.ticker.getD "", name := a.name, details := a.details
    precision := a.precision, knownCirculatingSupply := a.knownCirculatingSupply.getD 0
    timestamp := a.timestamp, addedAt := a.addedAt, balance := w.balanceOf a.id now
    media := w.assetMedia a, bridgeLocation := bridgeLocationInfo (a.bridgeLocation.getD default)
    rejectList := a.rejectList.map rejectListInfo }

/-- Whether `list_assets` lists a schema: an empty filter asks for every schema. -/
def wantsSchema (filter : List AssetSchema) (s : AssetSchema) : Bool :=
  filter.isEmpty || filter.contains s

/-- `list_assets`: each schema asked for gets its assets in database order, with their balances
as of `now`, whatever order or repetition the filter has; the others stay `none`. -/
def listAssets (w : Wallet) (filter : List AssetSchema := []) (now : Option Nat := none) :
    Assets :=
  let of (s : AssetSchema) : List DbAsset := w.db.assets.filter (·.schema == s)
  let uda (a : DbAsset) : AssetUDA := w.assetUda a (w.getAssetToken a.idx) now
  { nia := if wantsSchema filter .nia then some ((of .nia).map (w.assetNia · now)) else none
    uda := if wantsSchema filter .uda then some ((of .uda).map uda) else none
    cfa := if wantsSchema filter .cfa then some ((of .cfa).map (w.assetCfa · now)) else none
    ifa := if wantsSchema filter .ifa then some ((of .ifa).map (w.assetIfa · now)) else none
    bfa := if wantsSchema filter .bfa then some ((of .bfa).map (w.assetBfa · now)) else none }

/-- The token data of a UDA contract in the stash (`contract_wrapper` then `token_data`): a stash
without the contract fails, and the token is the first `tokens` value. -/
def udaTokenData (w : Wallet) (assetId : String) : Result TokenData := do
  let some g := w.stock.geneses.find? (toString ·.contractId == assetId)
    | throw (.internal (s!"Stock err: contract {assetId} is unknown. Probably you haven't " ++
        "imported the contract yet.\n\nIt may happen due to an RGB ops library bug, or " ++
        "indicate internal\ninconsistency and compromised data storage."))
  match (w.stock.globalValues g.contractId Schemas.gsTokens).head? with
  | some ⟨.tokenData t⟩ => return t
  | _ => throw (.internal "UDA requires global state `tokens` to have at least one item")

/-- `get_asset_metadata`: the asset must be known; the max and the known circulating supply are
the initial one unless stored; a UDA's token comes from its rows, its embedded media and reserves
from the stash, read only when the token row flags either. -/
def getAssetMetadata (w : Wallet) (assetId : String) : Result AssetMetadata := do
  let a ← w.asset? assetId
  let token ← match a.schema, w.getAssetToken a.idx with
    | .uda, some tl =>
      let t : Token := { index := tl.index, ticker := tl.ticker, name := tl.name
                         details := tl.details, media := tl.media, attachments := tl.attachments }
      if tl.embeddedMedia || tl.reserves then
        let full := Token.ofTokenData w.mediaDir (← w.udaTokenData assetId)
        pure (some { t with embeddedMedia := full.embeddedMedia, reserves := full.reserves })
      else pure (some t)
    | _, _ => pure none
  return { assetSchema := a.schema, initialSupply := a.initialSupply
           maxSupply := a.maxSupply.getD a.initialSupply
           knownCirculatingSupply := a.knownCirculatingSupply.getD a.initialSupply
           timestamp := a.timestamp, name := a.name, precision := a.precision, ticker := a.ticker
           details := a.details, token, bridgeLocation := a.bridgeLocation.map bridgeLocationInfo
           rejectList := a.rejectList.map rejectListInfo
           linkedFromContract := a.linkedFromContract, linkedToContract := a.linkedToContract }

/-! ## Media files -/

/-- The asset's media (`get_asset_medias`): its terms media, then a token's media and attachments,
each once. -/
def assetMedias (w : Wallet) (a : DbAsset) (token : Option TokenLight) : List Media :=
  let all := (w.assetMedia a).toList ++
    ((token.bind (·.media)).toList ++ ((token.map (·.attachments)).getD []).map (·.2))
  all.foldl (fun acc m => if acc.contains m then acc else acc ++ [m]) []

/-- `file_details` then `copy_media_file`: the file at `path` read, named by its digest in the
media directory. -/
def saveMediaFile (w : Wallet) (path : String) : FsM (Attachment × Media) := do
  let (a, m, bytes) ← FsM.ofResult (fileDetails (← get) w.mediaDir path)
  copyMediaFile path m bytes
  return (a, m)

/-- `discard_media_files`: remove the media files an operation saved before failing. -/
def discardMediaFiles (paths : List String) : FsM Unit :=
  modify fun fs => paths.foldl Backup.Fs.remove fs

/-- `save_provided_attachments`: every provided file is hashed first; then each attachment missing
from the media directory is copied from the provided file of its digest (the last one given).
`none`, with the files saved so far removed, when one is neither there nor provided; a failed copy
removes them too. Otherwise the paths saved. -/
def saveProvidedAttachments (w : Wallet) (attachments : List Attachment) (paths : List String) :
    FsM (Option (List String)) := do
  let mut provided : List (String × String) := []
  for p in paths do
    let h ← FsM.ofResult (hashFile (← get) p)
    provided := (provided.filter (·.1 != h)) ++ [(h, p)]
  let mut saved : List String := []
  for a in attachments do
    let digest := Hex.ofBytes a.digest
    let dst := Backup.join w.mediaDir digest
    if (← get).exists_ dst then continue
    let some src := provided.lookup digest | do discardMediaFiles saved; return none
    match ← FsM.attempt (copyFile src dst) with
    | .ok () => saved := saved ++ [dst]
    | .error e => discardMediaFiles saved; throw e
  return some saved

end Wallet

/-- `extract_attachments`: the media of a contract's terms, then a UDA token's media and its
attachments in id order. -/
def extractAttachments (schema : AssetSchema) (g : Genesis) : List Attachment :=
  let first (t : GlobalStateType) : Option StrictValue :=
    ((g.globals.find? t).bind (·.head?)).map (·.v)
  let terms := match first Schemas.gsTerms with
    | some (.contractTerms t) => t.media.toList
    | _ => []
  let token := match schema, first Schemas.gsTokens with
    | .uda, some (.tokenData t) => t.media.toList ++ t.attachments.map (·.2)
    | _, _ => []
  terms ++ token

end Rgb.Lib
