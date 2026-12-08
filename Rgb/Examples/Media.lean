import Rgb.Examples.Assets

/-!
# Media files

The media files of assets in the wallet's media directory, named by their digests: the files an
issuance reads and copies, the media a sender posts with a consignment and the proxies it skips,
the media a receiver fetches, decrypts and checks against the contract, or takes from the files
given with an out-of-band consignment, and the consistency check of going online.
-/

namespace Rgb.Examples.MediaScenario

open Rgb Rgb.Lib
open WalletScenario (alice2 alice3 sentOf handOver oobPath)
open TransferScenario (alice5 aliceO bob1 bobO world2 received)
open ProxyTransferScenario (wp endpoint opExp refreshed reported proxyOf url Refreshed)

/-! ## Files an issuance reads -/

def fileTxt : String := "a text file"
def qrPng : String := "\x89PNG\r\n\x1a\nqr code"
/-- Source files, an empty file and a directory. -/
def src : Backup.Fs :=
  [("/src/file.txt", Backup.Node.file fileTxt), ("/src/qrcode.png", .file qrPng),
   ("/src/empty", .file ""), ("/src/dir", .dir)].foldl (fun fs (p, n) => fs.write p n) {}
/-- The media of a file's text in `w`'s media directory. -/
def mediaOf (w : Wallet) (t mime : String) : Media :=
  ⟨w.getMediaDir ++ "/" ++ ProxyCrypto.sha256Hex t, ProxyCrypto.sha256Hex t, mime⟩

-- the media type is read from the file: a signature first, then plain text, else binary
#guard [qrPng, fileTxt, "tab\tand\r\nlines", "\x00\x01", "GIF89a.", "%PDF-1.7", "\xff\xd8\xff"].map
    fileMediaType
  == ["image/png", "text/plain", "text/plain", "application/octet-stream", "image/gif",
    "application/pdf", "image/jpeg"]
-- a PNG with an animation control chunk, a JPEG-LS file, a PDF marked as Illustrator's
#guard fileMediaType ("\x89PNG\r\n\x1a\n" ++ "".pushn 'x' 29 ++ "acTL") == "image/apng"
#guard fileMediaType "\xff\xd8\xff\xf7\x00" == "image/jls" &&
  fileMediaType "\xff\xd8\xff\xe0\x00" == "image/jpeg"
#guard fileMediaType "%PDF-1.4 AIPrivateData1" == "application/vnd.adobe.illustrator"
-- text is UTF-8: a lone byte above 127 is not; a char above 255 stands for its UTF-8
#guard fileMediaType "caf\xe9" == "application/octet-stream" && fileMediaType "₿" == "text/plain"
-- it is read in its first 16 lines only
#guard fileMediaType ("".intercalate ((List.replicate 16 "line\n")) ++ "\x00") == "text/plain" &&
  fileMediaType ("".intercalate ((List.replicate 15 "line\n")) ++ "\x00") ==
    "application/octet-stream"
-- and in its first 64 KiB only
#guard fileMediaType ("".pushn 'a' 65536 ++ "\x00") == "text/plain" &&
  fileMediaType ("".pushn 'a' 65535 ++ "\x00") == "application/octet-stream"

/-! ### UDA -/

/-- A UDA with a media file and two attachments, the text file twice. -/
def udaM : Result (Wallet × AssetUDA) × Backup.Fs :=
  (alice3.issueAssetUda 1700000800 "NFT" "Unique" (some "details") 0 (some "/src/file.txt")
    ["/src/qrcode.png", "/src/file.txt"]).exec src
#guard udaM.1.map (·.2.token) == .ok (some
  { index := 0, media := some (mediaOf alice3 fileTxt "text/plain"),
    attachments := [(0, mediaOf alice3 qrPng "image/png"),
      (1, mediaOf alice3 fileTxt "text/plain")] })
-- the files are copied into the media directory, named by their digests
#guard udaM.2.get? (mediaOf alice3 fileTxt "").filePath == some (.file fileTxt) &&
  udaM.2.get? (mediaOf alice3 qrPng "").filePath == some (.file qrPng)
#guard (udaM.2.children alice3.getMediaDir).length == 2
#guard udaM.1.map (fun (w, a) => (w.listAssets [.uda]).uda == some [a]) == .ok true
-- the most attachments, one file each time
def twenty : Result (Wallet × AssetUDA) × Backup.Fs :=
  (alice3.issueAssetUda 1 "NFT" "Unique" none 0 none (List.replicate 20 "/src/qrcode.png")).exec src
#guard twenty.1.map (·.2.token.map (·.attachments))
  == .ok (some ((List.range 20).map (·, mediaOf alice3 qrPng "image/png")))
/-- An issuance's error, on the source files. -/
def udaErr (w : Wallet) (precision : Nat) (media : Option String) (atts : List String := []) :
    Option Error :=
  match ((w.issueAssetUda 1 "NFT" "Unique" none precision media atts).exec src).1 with
  | .error e => some e
  | .ok _ => none
-- too many attachments come first, the files after the UTXO
#guard udaErr alice3 19 none (List.replicate 21 "/src/none")
  == some (.invalidAttachments "no more than 20 attachments are supported")
#guard udaErr alice3 19 (some "/src/none") == some (.invalidPrecision "precision is too high")
#guard udaErr alice2 0 (some "/src/none") == some .insufficientAllocationSlots
-- the media file, then each attachment: missing, empty, a directory
#guard udaErr alice3 0 (some "/src/none") == some (.invalidFilePath "/src/none")
#guard udaErr alice3 0 (some "/src/empty") == some (.emptyFile "/src/empty")
#guard udaErr alice3 0 (some "/src/dir") == some (.io "Is a directory (os error 21)")
#guard udaErr alice3 0 (some "/src/empty") ["/src/none"] == some (.emptyFile "/src/empty")
#guard udaErr alice3 0 none ["/src/qrcode.png", "/src/none"] == some (.invalidFilePath "/src/none")
#guard udaErr alice3 0 none ["/src/empty"] == some (.emptyFile "/src/empty")
-- a file copied before a later failure stays
#guard ((alice3.issueAssetUda 1 "NFT" "Unique" none 0 none ["/src/qrcode.png", "/src/none"]).exec
  src).2.get? (mediaOf alice3 qrPng "").filePath == some (.file qrPng)
-- a media file given from the media directory is not copied: the issuance adds its contract only
#guard let r := (alice3.issueAssetUda 1 "NFT" "Unique" none 0
    (some (mediaOf alice3 qrPng "").filePath)).exec udaM.2
  match r.1 with
  | .ok (_, a) => r.2 != udaM.2 && r.2.remove (alice3.issueConsignmentPath a.assetId) == udaM.2
  | .error _ => false

/-! ### CFA -/

/-- A CFA whose terms have the image as media. -/
def cfaM : Result (Wallet × AssetCFA) × Backup.Fs :=
  (alice3.issueAssetCfa 1700000900 "Collectible" none 0 [100] (some "/src/qrcode.png")).exec src
#guard cfaM.1.map (·.2.media) == .ok (some (mediaOf alice3 qrPng "image/png"))
#guard cfaM.1.map (fun (w, a) => (w.listAssets [.cfa]).cfa == some [a]) == .ok true
#guard cfaM.2.get? (mediaOf alice3 qrPng "").filePath == some (.file qrPng)
-- the contract's terms name it: an importer must have it
#guard cfaM.1.map (fun (w, a) => ((w.contractConsignment a.assetId).map fun c =>
    extractAttachments .cfa c.genesis) == .ok [⟨AssetsScenario.png, ProxyCrypto.sha256 qrPng⟩])
  == .ok true
/-- A CFA issuance's error. -/
def cfaErr (precision : Nat) (amounts : List Nat) (file : String) : Option Error :=
  match ((alice3.issueAssetCfa 1 "C" none precision amounts (some file)).exec src).1 with
  | .error e => some e
  | .ok _ => none
-- the file after the amounts, before the precision
#guard cfaErr 0 [] "/src/none" == some .noIssuanceAmounts
#guard cfaErr 19 [1] "/src/none" == some (.invalidFilePath "/src/none")
#guard cfaErr 0 [1] "/src/empty" == some (.emptyFile "/src/empty")

/-! ## Through a proxy -/

/-- Alice's UDA with a media file and an attachment, in the world of the proxy. -/
def aliceU : Result (Wallet × AssetUDA) × Backup.Fs :=
  (alice5.issueAssetUda world2.now "NFT" "Unique" none 0 (some "/src/file.txt")
    ["/src/qrcode.png"]).exec src
def udaId : String := aliceU.1.toOption.get!.2.assetId
def wU : World := { wp with fs := aliceU.2 }
/-- Bob's blind receive of any asset through the proxy. -/
def rU : Wallet × World × ReceiveData :=
  (bob1.receive wU false none .any (world2.now + 86400) [endpoint]
    (online := some bobO)).toOption.get!
def toU : Recipient :=
  { recipientId := rU.2.2.recipientId, assignment := .nonFungible, transportEndpoints := [endpoint]
    publicKey := some rU.2.2.publicKey, expirationTimestamp := some (world2.now + 86400) }
/-- Alice's send of the UDA to Bob, begun and ended in `world`. -/
def sendU (world : World) : Result (Wallet × World × OperationResult) := do
  let (w, op) ← aliceU.1.toOption.get!.1.sendBegin world aliceO [(udaId, [toU])] false 1 1 opExp
    (some endpoint)
  w.sendEnd world aliceO (w.signed op.psbt)
def sentU : Wallet × World × OperationResult := (sendU rU.2.1).toOption.get!
-- the proxy keeps the consignment and both media, encrypted for Bob
#guard (proxyOf sentU.2.1).transfers.toList.map (·.2.media.length) == [2]
-- Bob's refresh fetches the media of the asset it does not know, under their digests
def bobU1 : Refreshed := refreshed rU.1 sentU.2.1 bobO
#guard reported bobU1 rU.2.2.batchTransferIdx == some ⟨some .waitingConfirmations, none⟩
#guard bobU1.2.1.fs.get? (mediaOf bob1 fileTxt "").filePath == some (.file fileTxt) &&
  bobU1.2.1.fs.get? (mediaOf bob1 qrPng "").filePath == some (.file qrPng)
#guard (bobU1.1.listAssets [.uda]).uda.map (·.map (·.token)) == some [some
  { index := 0, media := some (mediaOf bob1 fileTxt "text/plain"),
    attachments := [(0, mediaOf bob1 qrPng "image/png")] }]
/-- `world` with each proxy changed by `f`. -/
def withProxies (world : World) (f : Proxy.Server → Proxy.Server) : World :=
  { world with proxies := world.proxies.map fun (u, s) => (u, f s) }
-- a proxy accepting fewer media than the asset's is refused; one not telling how many is skipped
#guard (sendU (withProxies rU.2.1 (·.configure fun c => { c with maxMedia := 1 }))).map
  (·.2.2) == .error .proxyTooManyMedia
#guard (sendU (withProxies rU.2.1 fun s => { s with info := { s.info with maxMedia := none } })).map
  (·.2.2) == .error .noValidTransportEndpoint
-- a media the proxy refuses fails the send: this one advertises more than it accepts
#guard (sendU (withProxies rU.2.1 fun s =>
    { s.configure fun c => { c with maxMedia := 1 } with info := s.info })).map (·.2.2)
  == .error .proxyTooManyMedia
-- a media file missing from the sender's media directory fails the send
#guard (sendU { rU.2.1 with fs := {} }).map (·.2.2)
  == .error (.io "No such file or directory (os error 2)")
/-- Alice's donation of the UDA to Bob, begun in the world of Bob's receive, ended in `world`. -/
def donateU (world : World) : Result (Wallet × World × OperationResult) := do
  let (w, op) ← aliceU.1.toOption.get!.1.sendBegin rU.2.1 aliceO [(udaId, [toU])] true 1 1 opExp
    (some endpoint)
  w.sendEnd world aliceO (w.signed op.psbt)
/-- That world with each proxy changed by `f` and no HTTP client built. -/
def noClient (f : Proxy.Server → Proxy.Server) : World :=
  { withProxies rU.2.1 f with clientBuildError := some "builder error" }
-- an endpoint's client is built before its proxy is asked for its max_media: a donation, which
-- registers nothing on the sender proxy, fails there whatever the proxy tells
#guard (donateU rU.2.1).isOk
#guard [noClient id, noClient fun s => { s with info := { s.info with maxMedia := none } },
    noClient (·.configure fun c => { c with maxMedia := 1 })].all fun world =>
  (donateU world).map (·.2.2) == .error (.restClientBuild "builder error")
-- media the proxy no longer has: Bob refuses the transfer, which fails
def mediaDropped : World := withProxies sentU.2.1 fun s =>
  { s with
    transfers := OrdMap.ofList (s.transfers.toList.map fun (k, t) => (k, { t with media := [] })) }
def bobU2 : Refreshed := refreshed rU.1 mediaDropped bobO
#guard reported bobU2 rU.2.2.batchTransferIdx == some ⟨some .failed, none⟩
#guard (bobU2.1.listAssets [.uda]).uda == some [] && bobU2.2.1.fs.children bob1.getMediaDir == []
-- media that does not decrypt, or is not the contract's: the refresh of the transfer fails and
-- nothing is saved
def mediaSwapped : World := withProxies sentU.2.1 fun s =>
  { s with transfers := OrdMap.ofList (s.transfers.toList.map fun (k, t) =>
      (k, { t with media := t.media.map fun (i, _) => (i, .plain (.bytes "forged")) })) }
def bobU3 : Refreshed := refreshed rU.1 mediaSwapped bobO
#guard (reported bobU3 rU.2.2.batchTransferIdx).map (·.failure)
  == some (some (.invalidEncryptedBlob "unsupported encryption version 102"))
#guard bobU3.2.1.fs.children bob1.getMediaDir == []
def bobKey : ProxyCrypto.SecretKey :=
  ⟨((rU.1.db.batch? rU.2.2.batchTransferIdx).bind (·.operationSecretKey)).getD ""⟩
/-- Each media id with other bytes encrypted for Bob under its digest. -/
def mediaForged : World := withProxies sentU.2.1 fun s =>
  { s with transfers := OrdMap.ofList (s.transfers.toList.map fun (k, t) =>
      let keys := ProxyCrypto.deriveShared bobKey t.senderPk
      let forged (f : String) : String × ProxyCrypto.Blob :=
        (keys.mediaId (ProxyCrypto.sha256Hex f),
          ProxyCrypto.Blob.encrypt (.bytes "forged") keys.symKey (ProxyCrypto.sha256Hex f))
      (k, { t with media := [forged fileTxt, forged qrPng] })) }
def bobU4 : Refreshed := refreshed rU.1 mediaForged bobO
#guard (reported bobU4 rU.2.2.batchTransferIdx).map (·.failure) == some (some .hashMismatch)
#guard bobU4.2.1.fs.children bob1.getMediaDir == []

/-! ## Out of band -/

/-- Bob's out-of-band receive of any asset, and Alice's send of the UDA to it. -/
def rO : Wallet × ReceiveData :=
  received (bob1.blindReceive wU none .any (world2.now + 86400))
def consO : Consignment :=
  let r := (aliceU.1.toOption.get!.1.sendBegin wU aliceO
    [(udaId, [{ recipientId := rO.2.recipientId, assignment := .nonFungible }])] false 1 1
    opExp).bind fun (w, op) => w.sendEnd wU aliceO (w.signed op.psbt)
  sentOf r.toOption.get!
/-- The statuses Bob's provision of it gives, with the media files given. -/
def providedO (paths : List String) : Result (List (Nat × RefreshedTransfer) × Backup.Fs) :=
  (rO.1.provideOutOfBandConsignment (handOver wU consO) bobO oobPath paths).map
    fun (_, world, out) => (out, world.fs)
-- the files given are read first: a missing one fails the provision
#guard (providedO ["/src/none"]).map (·.1) == .error (.io "No such file or directory (os error 2)")
-- without its media the consignment is refused, failing the receive; with it, it is accepted
#guard (providedO []).map (·.1) == .ok [(rO.2.batchTransferIdx, ⟨some .failed, none⟩)]
#guard (providedO ["/src/qrcode.png"]).map (·.1)
  == .ok [(rO.2.batchTransferIdx, ⟨some .failed, none⟩)]
#guard (providedO ["/src/file.txt", "/src/qrcode.png"]).map (·.1)
  == .ok [(rO.2.batchTransferIdx, ⟨some .waitingBroadcast, none⟩)]
#guard (providedO ["/src/file.txt", "/src/qrcode.png"]).map (fun (_, fs) =>
    fs.get? (mediaOf bob1 qrPng "").filePath) == .ok (some (.file qrPng))

/-! ## Going online -/

-- every media the database knows must be a file of the media directory
#guard (bobU1.1.goOnline bobU1.2.1).2.2 == .ok ()
#guard (bobU1.1.goOnline { bobU1.2.1 with fs := {} }).2.2
  == .error (.inconsistency "DB media do not match with the ones stored in media directory")

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.MediaScenario
