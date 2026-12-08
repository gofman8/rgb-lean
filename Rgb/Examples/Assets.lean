import Rgb.Examples.Contracts
import Rgb.Examples.ReceiveInvoice

/-!
# Asset objects, listings and metadata

The objects issuance returns and `list_assets` lists, by schema and filter; `get_asset_metadata`
of assets issued, imported, received, inflated, linked and minted; a UDA token with embedded
media, attachments and a proof of reserves, its media rows shared by digest; a received contract
in the stash from its acceptance.
-/

namespace Rgb.Examples.AssetsScenario

open Rgb Rgb.Lib
open WalletScenario (alice0 alice3 alice4 alice4u issued usdt addr1)
open TransferScenario (bob1 bob3 world2)
open ContractsScenario (bobImported ifaIssued ifaId bobIfa bobSettled130)
open MintScenario (bridgeHex issuedB bfa bobC2 bobC3 aliceE1)
open ReceiveInvoiceScenario (fiveSchemas assetOf)

/-! ## The media directory and empty listings -/

#guard alice0.getMediaDir == "/data/" ++ alice0.fingerprint ++ "/media_files"
-- every schema is listed, with no asset
#guard alice3.listAssets ==
  { nia := some [], uda := some [], cfa := some [], ifa := some [], bfa := some [] }

/-! ## Issued objects and listings -/

-- the NIA object issuance returns is the one listed
#guard alice4.listAssets [.nia] == { nia := some [issued.2] }
#guard issued.2 == { assetId := usdt, ticker := "USDT", name := "Tether", details := none
                     precision := 2, issuedSupply := 1000, timestamp := 1700000700
                     addedAt := 1700000700, balance := ⟨1000, 1000, 1000⟩, media := none }
#guard alice4.listAssets [.cfa] == { cfa := some [] }
#guard alice4u.listAssets [] == alice4u.listAssets AssetSchema.all
-- a UDA's token: the fixed index, nothing else
def udaIssued : Wallet × AssetUDA :=
  ((alice4.issueAssetUda 1700000800 "NFT" "Unique" none 0).exec {}).1.toOption.get!
def udaId : String := udaIssued.2.assetId
#guard udaIssued.2.token == some { index := 0 } && udaIssued.2.media == none
#guard alice4u.listAssets [.uda] == { uda := some [udaIssued.2] }
-- a CFA has no ticker; its metadata has none either
def cfaIssued : Wallet × AssetCFA :=
  ((alice4.issueAssetCfa 1700000900 "Collectible" (some "Rare") 0 [300, 300]).exec
    {}).1.toOption.get!
#guard (cfaIssued.2.name, cfaIssued.2.details, cfaIssued.2.issuedSupply, cfaIssued.2.balance)
  == ("Collectible", some "Rare", 600, ⟨600, 600, 600⟩)
#guard (cfaIssued.1.listAssets [.cfa]).cfa == some [cfaIssued.2]
#guard (cfaIssued.1.getAssetMetadata cfaIssued.2.assetId).map
    (fun m => (m.ticker, m.initialSupply, m.maxSupply, m.details))
  == .ok (none, 600, 600, some "Rare")
-- an issuance on a file system writes its contract at its asset's path in the assets directory
-- (`issue_contract`), the consignment path `list_transfers` gives the issuance
/-- The file systems Alice's CFA and UDA issuances leave. -/
def cfaFs : Backup.Fs :=
  ((alice4.issueAssetCfa 1700000900 "Collectible" (some "Rare") 0 [300, 300]).exec {}).2
def udaFs : Backup.Fs := ((alice4.issueAssetUda 1700000800 "NFT" "Unique" none 0).exec {}).2
/-- The contract a file system holds at `w`'s issuance path of `assetId`, as its asset id. -/
def issuedAt (fs : Backup.Fs) (w : Wallet) (assetId : String) : Option String :=
  match fs.get? (w.issueConsignmentPath assetId) with
  | some (.rgb f _) => (f.loadConsignment false).toOption.map (toString ·.contractId)
  | _ => none
#guard issuedAt cfaFs cfaIssued.1 cfaIssued.2.assetId == some cfaIssued.2.assetId &&
  issuedAt udaFs udaIssued.1 udaId == some udaId

/-! ## Metadata -/

def usdtMetadata : AssetMetadata :=
  { assetSchema := .nia, initialSupply := 1000, maxSupply := 1000, knownCirculatingSupply := 1000
    timestamp := 1700000700, name := "Tether", precision := 2, ticker := some "USDT"
    details := none, token := none, bridgeLocation := none, rejectList := none
    linkedFromContract := none, linkedToContract := none }
#guard alice4.getAssetMetadata usdt == .ok usdtMetadata
-- received or imported, the asset has the issuer's metadata
#guard bob3.getAssetMetadata usdt == .ok usdtMetadata
#guard bobImported.getAssetMetadata usdt == .ok usdtMetadata
-- an unknown asset; a contract not imported yet; a minted consignment waiting for its lock
#guard alice4.getAssetMetadata "" == .error (.assetNotFound "")
#guard bob1.getAssetMetadata usdt == .error (.assetNotFound usdt)
#guard bobC2.1.getAssetMetadata bfa == .error (.assetNotFound bfa)
-- a received contract is in the stash from its acceptance, before the transfer settles
#guard bob3.db.batchTransfers.map (·.status) == [.waitingBroadcast]
#guard (bob3.contractConsignment usdt).isOk
-- each schema's contract, imported, has the issuer's metadata
#guard AssetSchema.all.all fun s =>
  let id := assetOf s
  let imported := (fiveSchemas.contractConsignment id).bind fun c =>
    ((bob1.importLoadedContract world2.now c).exec {}).1
  (imported.bind (·.getAssetMetadata id)) == fiveSchemas.getAssetMetadata id

/-! ## IFA supplies and reject lists -/

#guard (ifaIssued.2.initialSupply, ifaIssued.2.maxSupply, ifaIssued.2.knownCirculatingSupply,
  ifaIssued.2.rejectList) == (100, 150, 100, some (.url "https://rl.test"))
#guard (ifaIssued.1.listAssets [.ifa]).ifa == some [ifaIssued.2]
#guard (ifaIssued.1.getAssetMetadata ifaId).map
    (fun m => (m.initialSupply, m.maxSupply, m.knownCirculatingSupply, m.rejectList))
  == .ok (100, 150, 100, some (.url "https://rl.test"))
-- an inflation of 30 is known to its issuer at once, to an importer once received and settled
def supplies (w : Wallet) (id : String) : Result (Nat × Nat × Nat) :=
  (w.getAssetMetadata id).map fun m => (m.initialSupply, m.maxSupply, m.knownCirculatingSupply)
#guard supplies IfaOperations.a2 IfaOperations.inf == .ok (100, 150, 130)
#guard supplies bobIfa ifaId == .ok (100, 150, 100)
#guard supplies bobSettled130 ifaId == .ok (100, 150, 130)

/-! ## BFA bridges, reject lists and minted supplies -/

#guard (issuedB.2.knownCirculatingSupply, issuedB.2.bridgeLocation, issuedB.2.rejectList)
  == (0, .evm ⟨1, bridgeHex⟩, none)
#guard (issuedB.1.listAssets [.bfa]).bfa == some [issuedB.2]
#guard (issuedB.1.getAssetMetadata bfa).map
    (fun m => (m.initialSupply, m.maxSupply, m.knownCirculatingSupply, m.bridgeLocation))
  == .ok (0, 0, 0, some (.evm ⟨1, bridgeHex⟩))
-- an EVM reject list, on the bridge's chain
def bfaRl : Wallet × AssetBFA :=
  (alice3.issueAssetBfa 1 "₿" "Bridged" 0 2 1 addr1 (rejectListAddress := some addr1)).toOption.get!
#guard bfaRl.2.rejectList == some (.evm ⟨1, addr1⟩)
#guard (bfaRl.1.listAssets [.bfa]).bfa.map (·.map (·.rejectList)) == some [some (.evm ⟨1, addr1⟩)]
#guard (bfaRl.1.getAssetMetadata bfaRl.2.assetId).map (·.rejectList)
  == .ok (some (.evm ⟨1, addr1⟩))
-- the supply the bridge accounts, after a mint, for its sender and its receiver
#guard (aliceE1.getAssetMetadata bfa).map (·.knownCirculatingSupply) == .ok 500
#guard (bobC3.1.getAssetMetadata bfa).map (·.knownCirculatingSupply) == .ok 500

/-! ## Linked contracts -/

def links (w : Wallet) (id : String) : Result (Option String × Option String) :=
  (w.getAssetMetadata id).map fun m => (m.linkedFromContract, m.linkedToContract)
#guard links IfaOperations.a4 IfaOperations.kid == .ok (some IfaOperations.inf, none)
#guard links IfaOperations.linked.1 IfaOperations.inf == .ok (none, some IfaOperations.kid)
#guard links IfaOperations.a1 IfaOperations.inf == .ok (none, none)

/-! ## A UDA token with media, attachments, embedded media and reserves -/

def png : MediaType := { ty := "image", subtype := some "png", charset := none }
def txt : MediaType := { ty := "text", subtype := some "plain", charset := none }
/-- Media files given to Bob: two PNG images and a text. -/
def termsPng : String := "\x89PNG\r\n\x1a\nterms"
def zeroPng : String := "\x89PNG\r\n\x1a\nzero"
def tokenTxt : String := "the token's own text"
def givenFs : Backup.Fs :=
  [("/given/terms.png", termsPng), ("/given/zero.png", zeroPng), ("/given/token.txt", tokenTxt)]
    |>.foldl (fun fs (p, t) => fs.write p (.file t)) {}
def givenPaths : List String := ["/given/terms.png", "/given/zero.png", "/given/token.txt"]
/-- A token no rgb-lib issuance makes: attachment 1 has the token's media file as a PNG. -/
def tokenFull : TokenData :=
  { index := ⟨0⟩, ticker := some ⟨"TKN"⟩, name := some ⟨"Token"⟩, details := some ⟨"one of a kind"⟩
    preview := some ⟨png, [1, 2, 3]⟩, media := some ⟨txt, ProxyCrypto.sha256 tokenTxt⟩
    attachments := [(0, ⟨png, ProxyCrypto.sha256 zeroPng⟩), (1, ⟨png, ProxyCrypto.sha256 tokenTxt⟩)]
    reserves := some ⟨default, [9]⟩ }
/-- Alice's UDA contract with that token and a media in its terms. -/
def udaFull : Consignment :=
  let c := (udaIssued.1.contractConsignment udaId).toOption.get!
  let globals := (c.genesis.globals.insert Schemas.gsTokens [⟨.tokenData tokenFull⟩]).insert
    Schemas.gsTerms [⟨.contractTerms ⟨⟨""⟩, some ⟨png, ProxyCrypto.sha256 termsPng⟩⟩⟩]
  { c with genesis := { c.genesis with globals } }
def fullId : String := toString udaFull.contractId
/-- Bob's import of it with the media files given, on the file system holding them. -/
def importU (paths : List String) (fs : Backup.Fs := givenFs) (w : Wallet := bob1) :
    Result Wallet × Backup.Fs :=
  (w.importLoadedContract world2.now udaFull paths).exec fs
def bobU : Wallet := (importU givenPaths).1.toOption.get!
/-- The media of a file's text in `w`'s media directory. -/
def mediaAt (w : Wallet) (t : String) (mime : String) : Media :=
  ⟨w.getMediaDir ++ "/" ++ ProxyCrypto.sha256Hex t, ProxyCrypto.sha256Hex t, mime⟩
-- the media a contract defines must be in the media directory or given; when one is missing the
-- import fails and leaves no media behind; an extra file given is ignored
#guard (importU []).1.map (·.coloredNext)
  == .error (.invalidAttachments "media defined by the contract was not provided")
#guard (importU ["/given/terms.png", "/given/token.txt"]).1.map (·.coloredNext)
  == .error (.invalidAttachments "media defined by the contract was not provided")
#guard (importU ["/given/terms.png", "/given/token.txt"]).2.children bob1.getMediaDir == []
#guard ((importU givenPaths).2.children bob1.getMediaDir).length == 3
#guard (importU givenPaths).2.get? (mediaAt bobU zeroPng "").filePath == some (.file zeroPng)
-- the files given are all read first: a missing one fails with the file system's error
#guard (importU ("/given/none" :: givenPaths)).1.map (·.coloredNext)
  == .error (.io "No such file or directory (os error 2)")
-- media already in the media directory need not be given
#guard (importU [] (importU givenPaths).2).1.isOk
#guard (importU [] (importU givenPaths).2).1.map (·.db.media.length) == .ok 3
-- listed: the terms media, the token's media and attachments; the media type first saved for a
-- digest is the one kept
#guard (bobU.listAssets [.uda]).uda.map (·.map fun a => (a.media, a.token))
  == some [(some (mediaAt bobU termsPng "image/png"),
    some { index := 0, ticker := some "TKN", name := some "Token", details := some "one of a kind"
           embeddedMedia := true, media := some (mediaAt bobU tokenTxt "text/plain")
           attachments := [(0, mediaAt bobU zeroPng "image/png"),
             (1, mediaAt bobU tokenTxt "text/plain")]
           reserves := true })]
#guard (bobU.getAssetMetadata fullId).map (·.token)
  == .ok (some { index := 0, ticker := some "TKN", name := some "Token"
                 details := some "one of a kind", embeddedMedia := some ⟨"image/png", [1, 2, 3]⟩
                 media := some (mediaAt bobU tokenTxt "text/plain")
                 attachments := [(0, mediaAt bobU zeroPng "image/png"),
                   (1, mediaAt bobU tokenTxt "text/plain")]
                 reserves := some ⟨default, [9]⟩ })
#guard bobU.db.media.map (·.mime) == ["image/png", "text/plain", "image/png"]
#guard bobU.db.tokenMedias.length == 3
-- embedded media and reserves are read from the stash, only for a token flagging them
#guard ({ bobU with stock := {} }.getAssetMetadata fullId) matches .error (.internal _)
#guard { bobU with stock := {} }.listAssets [.uda] == bobU.listAssets [.uda]
#guard { udaIssued.1 with stock := {} }.getAssetMetadata udaId == udaIssued.1.getAssetMetadata udaId

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.AssetsScenario
