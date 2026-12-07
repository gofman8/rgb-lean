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

end Wallet

end Rgb.Lib
