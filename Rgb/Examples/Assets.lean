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
  (alice4.issueAssetUda 1700000800 "NFT" "Unique" none 0).toOption.get!
def udaId : String := udaIssued.2.assetId
#guard udaIssued.2.token == some { index := 0 } && udaIssued.2.media == none
#guard alice4u.listAssets [.uda] == { uda := some [udaIssued.2] }
-- a CFA has no ticker; its metadata has none either
def cfaIssued : Wallet × AssetCFA :=
  (alice4.issueAssetCfa 1700000900 "Collectible" (some "Rare") 0 [300, 300]).toOption.get!
#guard (cfaIssued.2.name, cfaIssued.2.details, cfaIssued.2.issuedSupply, cfaIssued.2.balance)
  == ("Collectible", some "Rare", 600, ⟨600, 600, 600⟩)
#guard (cfaIssued.1.listAssets [.cfa]).cfa == some [cfaIssued.2]
#guard (cfaIssued.1.getAssetMetadata cfaIssued.2.assetId).map
    (fun m => (m.ticker, m.initialSupply, m.maxSupply, m.details))
  == .ok (none, 600, 600, some "Rare")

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
  let imported := (fiveSchemas.contractConsignment id).bind (bob1.importLoadedContract world2.now ·)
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

def bytes32 (b : Nat) : Bytes := List.replicate 32 b.toUInt8
def png : MediaType := { ty := "image", subtype := some "png", charset := none }
def txt : MediaType := { ty := "text", subtype := some "plain", charset := none }
/-- A token no rgb-lib issuance makes: attachment 1 shares its digest with the token's media. -/
def tokenFull : TokenData :=
  { index := ⟨0⟩, ticker := some ⟨"TKN"⟩, name := some ⟨"Token"⟩, details := some ⟨"one of a kind"⟩
    preview := some ⟨png, [1, 2, 3]⟩, media := some ⟨txt, bytes32 7⟩
    attachments := [(0, ⟨png, bytes32 8⟩), (1, ⟨png, bytes32 7⟩)]
    reserves := some ⟨default, [9]⟩ }
/-- Alice's UDA contract with that token and a media in its terms. -/
def udaFull : Consignment :=
  let c := (udaIssued.1.contractConsignment udaId).toOption.get!
  let globals := (c.genesis.globals.insert Schemas.gsTokens [⟨.tokenData tokenFull⟩]).insert
    Schemas.gsTerms [⟨.contractTerms ⟨⟨""⟩, some ⟨png, bytes32 5⟩⟩⟩]
  { c with genesis := { c.genesis with globals } }
def fullId : String := toString udaFull.contractId
def bobU : Wallet := (bob1.importLoadedContract world2.now udaFull).toOption.get!
/-- The media of digest `bytes32 b` in `w`'s media directory. -/
def mediaAt (w : Wallet) (b : Nat) (mime : String) : Media :=
  ⟨w.getMediaDir ++ "/" ++ Hex.ofBytes (bytes32 b), Hex.ofBytes (bytes32 b), mime⟩
-- listed: the terms media, the token's media and attachments; the media type first saved for a
-- digest is the one kept
#guard (bobU.listAssets [.uda]).uda.map (·.map fun a => (a.media, a.token))
  == some [(some (mediaAt bobU 5 "image/png"),
    some { index := 0, ticker := some "TKN", name := some "Token", details := some "one of a kind"
           embeddedMedia := true, media := some (mediaAt bobU 7 "text/plain")
           attachments := [(0, mediaAt bobU 8 "image/png"), (1, mediaAt bobU 7 "text/plain")]
           reserves := true })]
#guard (bobU.getAssetMetadata fullId).map (·.token)
  == .ok (some { index := 0, ticker := some "TKN", name := some "Token"
                 details := some "one of a kind", embeddedMedia := some ⟨"image/png", [1, 2, 3]⟩
                 media := some (mediaAt bobU 7 "text/plain")
                 attachments := [(0, mediaAt bobU 8 "image/png"), (1, mediaAt bobU 7 "text/plain")]
                 reserves := some ⟨default, [9]⟩ })
#guard bobU.db.media.map (·.mime) == ["image/png", "text/plain", "image/png"]
#guard bobU.db.tokenMedias.length == 3
-- embedded media and reserves are read from the stash, only for a token flagging them
#guard ({ bobU with stock := {} }.getAssetMetadata fullId) matches .error (.internal _)
#guard { bobU with stock := {} }.listAssets [.uda] == bobU.listAssets [.uda]
#guard { udaIssued.1 with stock := {} }.getAssetMetadata udaId == udaIssued.1.getAssetMetadata udaId

end Rgb.Examples.AssetsScenario
