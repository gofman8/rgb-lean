import Rgb.Lib.Vanilla
import Rgb.Lib.Assets
import Rgb.Ops.Builder

/-!
# Issuance

`issue_asset_nia`, `_cfa`, `_uda`, `_ifa` and `_bfa` create a contract whose
genesis assigns state to the wallet's own UTXOs. Issuance is offline. Inputs are
checked in rgb-lib's order; every allocation goes to a different UTXO (asset
state to a UTXO with a free slot, inflation/link/mint rights to an empty one).
The genesis is made by rgb-ops' contract builder, which sorts each type's
assignments by seal and validates it; the contract is imported into the stash, and recorded as a
settled incoming transfer of kind `issuance`; the issuer returns the asset object of its schema.
-/

namespace Rgb.Lib

open Backup (FsM)

/-! ## Input checks -/

/-- `check_ticker`: all uppercase, then a `Ticker` (a letter, then letters or digits, 1 to 8). -/
def checkTicker (t : String) : Result Unit :=
  if t.toUpper != t then .error (.invalidTicker "ticker needs to be all uppercase")
  else (Ticker.check t).mapError .invalidTicker

/-- `check_unicode_ticker` (BFA): 1 to 8 Unicode characters. -/
def checkUnicodeTicker (t : String) : Result Unit :=
  if t.length == 0 then .error (.invalidTicker "ticker must contain at least one character.")
  else if t.length > 8 then
    .error (.invalidTicker s!"ticker has {t.length} characters, while at most 8 are allowed.")
  else .ok ()

/-- `check_name`: ASCII, 1 to 40 chars; a control character passes (`Name.check`). -/
def checkName (n : String) : Result Unit := (Name.check n).mapError .invalidName

/-- `check_details`: 1 to 255 UTF-8 bytes. -/
def checkDetails (d : String) : Result Unit :=
  if d.isEmpty then .error (.invalidDetails "ident must contain at least one character")
  else (Details.check d).mapError .invalidDetails

/-- `check_precision`: 0 to 18. -/
def checkPrecision (p : Nat) : Result Precision :=
  match Precision.ofNat? p with
  | some x => .ok x
  | none => .error (.invalidPrecision "precision is too high")

/-- `check_reject_list_url`: ASCII, 1 to 8000 chars; a control character passes. -/
def checkRejectListUrl (u : String) : Result Unit :=
  (RejectListUrl.check u).mapError .invalidRejectListUrl

/-- `add_global_state(..).expect(msg)`: the contract builder runs the strict-types check, and
rgb-lib panics where it fails (a name or URL with a control character). Model text of the
`internal` error: the `expect` message. -/
def addGlobal (v : StrictValue) (msg : String) : Result Unit :=
  if v.wellFormed then .ok () else .error (.internal msg)

/-- `check_contract_address`: `0x` then exactly 40 hex digits, read as 20 bytes. -/
def checkContractAddress (a : String) : Result EvmAddress :=
  if !a.startsWith "0x" then .error (.invalidEvmContractAddress "address must start with 0x")
  else
    let h := (a.drop 2).toString
    match Hex.toBytes? h with
    | some b => if b.length == 20 then .ok ⟨b⟩ else .error invalid
    | none => .error invalid
where
  invalid : Error := .invalidEvmContractAddress "address must be 20 hex-encoded bytes"

/-- The sum of `amounts`, added left to right (`try_fold`): a zero fails with
`invalidAmountZero` and a partial sum above `u64::MAX` with `tooHigh`, whichever comes first. -/
def sumAmounts (amounts : List Nat) (tooHigh : Error) : Result Nat :=
  amounts.foldlM (fun acc x => do
    if x == 0 then throw .invalidAmountZero
    if acc + x > Bound.u64 then throw tooHigh
    return acc + x) 0

/-- `get_total_issue_amount`: at least one amount unless empty is allowed, then `sumAmounts`. -/
def totalIssueAmount (amounts : List Nat) (allowEmpty : Bool := false) : Result Nat := do
  if amounts.isEmpty && !allowEmpty then throw .noIssuanceAmounts
  sumAmounts amounts .tooHighIssuanceAmounts

/-- `get_total_inflation_amount`: `sumAmounts`, then, for a list that is not empty,
`issued + sum` fits `u64`. -/
def totalInflationAmount (amounts : List Nat) (issued : Nat) : Result Nat := do
  let s ← sumAmounts amounts .tooHighInflationAmounts
  if amounts.isEmpty then return 0
  if issued + s > Bound.u64 then throw .tooHighInflationAmounts
  return s

namespace Wallet

def checkSchemaSupport (w : Wallet) (s : AssetSchema) : Result Unit :=
  if w.data.supportedSchemas.contains s then .ok () else .error (.unsupportedSchema s)

/-- Distinct UTXOs for the issued allocations: `true` asks for an empty UTXO; `now` tells which
reusable invoices are live. -/
def pickIssueUtxos (w : Wallet) (needsEmpty : List Bool) (now : Nat) : Result (List DbTxo) := do
  let mut picked : List DbTxo := []
  for empty in needsEmpty do
    let t ← w.getUtxo (picked.map (·.outpoint)) false (if empty then some 0 else none) (some now)
    picked := picked ++ [t]
  return picked

/-- A linked-from contract must be known, of a schema with links, and not linked yet. -/
def checkLinkedFrom (w : Wallet) (id : String) : Result Unit := do
  let some a := w.db.asset? id | throw (.unknownLinkedContract id)
  if !a.schema.supportsLink then
    throw (.invalidLinkedContract id s!"schema {a.schema.name} doesn't support links")
  if let some to := a.linkedToContract then
    throw (.invalidLinkedContract id s!"it's already linked to contract {to}")

/-- The linked-from contract of an issuance: its id must read as a contract id
(`ContractId::from_str`), then, unless the contract checks are skipped, `checkLinkedFrom`. Gives
the id's text. -/
def checkLinkedFromId (w : Wallet) (linkedFrom : Option String) (skipContractChecks : Bool) :
    Result (Option String) := do
  let some l := linkedFrom | return none
  let some l' := contractIdText? l | throw (.invalidContractId l)
  if !skipContractChecks then w.checkLinkedFrom l'
  return some l'

/-- A step of rgb-lib's contract builder, which rgb-lib expects to succeed: a failure is the
`internal` error of the `expect` message. -/
def expectBuilt {α : Type} (b : Built α) (msg : String) : Result α :=
  b.mapError fun _ => .internal msg

/-- A call of rgb-lib's contract builder, with the message rgb-lib expects it with. -/
structure BuilderStep where
  call : ContractBuilder → Built ContractBuilder
  msg : String

namespace BuilderStep
/-- `add_global_state`. -/
def global (name : String) (v : StrictValue) (msg : String) : BuilderStep :=
  ⟨fun c => c.addGlobalState name v, msg⟩
/-- `add_fungible_state`. -/
def fungible (name : String) (s : BuilderSeal GenesisSeal) (v : UInt64) : BuilderStep :=
  ⟨fun c => c.addFungibleState name s v, "invalid global state data"⟩
/-- `add_data`. -/
def data (name : String) (s : BuilderSeal GenesisSeal) (v : StrictValue) : BuilderStep :=
  ⟨fun c => c.addData name s v, "invalid global state data"⟩
/-- `add_rights`. -/
def rights (name : String) (s : BuilderSeal GenesisSeal) (msg : String) : BuilderStep :=
  ⟨fun c => c.addRights name s, msg⟩
end BuilderStep

/-- The contract rgb-ops' contract builder issues (`ContractBuilder::with`, `issue_contract`)
after rgb-lib's calls in its order: global states and allocations by name; the builder sorts
each owned type's assignments by seal and validates the genesis ("issuance should succeed"). -/
def issueContract (w : Wallet) (schema : AssetSchema) (now : Nat) (steps : List BuilderStep) :
    Result Consignment := do
  let mut c := ContractBuilder.of {} schema.rules w.chainNet
  for st in steps do
    c ← expectBuilt (st.call c) st.msg
  return (← expectBuilt (c.issueContractRaw now) "issuance should succeed").consignment

/-- The genesis of `issueContract`. -/
def issueGenesis (w : Wallet) (schema : AssetSchema) (now : Nat) (steps : List BuilderStep) :
    Result Genesis :=
  (w.issueContract schema now steps).map (·.genesis)

/-- Size of a contract file in the model: the container's head and the genesis' encoding. -/
def contractFileSize (c : Consignment) : Nat := 7 + (encode c.genesis).length

/-- `issue_contract` on a file system: the contract written at its asset's path in the assets
directory (`get_issue_consignment_path`). -/
def writeIssuedContract (w : Wallet) (c : Consignment) : FsM Unit :=
  modify fun fs => fs.write (w.issueConsignmentPath (toString c.genesis.contractId))
    (.rgb (c.save false) (contractFileSize c))

/-- Import the genesis, save the asset (`add_asset_to_db`) and record the issuance as a settled
transfer. -/
def finalizeIssuance (w : Wallet) (now : Nat) (g : Genesis)
    (allocs : List (DbTxo × Assignment)) (data : AssetData) : Result (Wallet × DbAsset) := do
  let (asset, db) := w.db.addAsset data
  let (bi, db) := db.freshBatch
  let (ati, db) := db.fresh
  let (ti, db) := db.fresh
  let batch : DbBatchTransfer :=
    { idx := bi, status := .settled, createdAt := now, updatedAt := now, minConfirmations := 0
      incoming := true }
  let mut db := { db.addBatch batch with
    assetTransfers := db.assetTransfers ++ [⟨ati, true, bi, some asset.id, none⟩]
    transfers := db.transfers ++ [{ idx := ti, assetTransferIdx := ati }] }
  for (t, a) in allocs do
    let (ci, d) := db.fresh
    db := { d with colorings := d.colorings ++ [⟨ci, t.idx, ati, .issue, a⟩] }
  db := { db with backupInfo := { db.backupInfo with lastOperationTimestamp := now } }
  let stock ← (w.stock.consumeGenesis g).mapError fun e => .internal (reprStr e)
  return ({ w with db, stock }, asset)

/-- Genesis seal on a UTXO with a blinding (`BlindSeal::new_random`) derived from the time, the
position and the count `n` of the wallet's assets, so no two issuances of a wallet share one. -/
def issueSeal (n now i : Nat) (t : DbTxo) : BuilderSeal GenesisSeal :=
  .revealed ⟨t.outpoint.txid, t.outpoint.vout, (now * 1000 + i + 1000000000000 * n).toUInt64⟩

def terms : ContractTerms := ⟨⟨""⟩, none⟩

/-- `issue_asset_nia(ticker, name, precision, amounts)`. -/
def issueAssetNia (w : Wallet) (now : Nat) (ticker name : String) (precision : Nat)
    (amounts : List Nat) : Result (Wallet × AssetNIA) := do
  w.checkSchemaSupport .nia
  let total ← totalIssueAmount amounts
  checkTicker ticker
  checkName name
  let p ← checkPrecision precision
  let spec : AssetSpec := ⟨⟨ticker⟩, ⟨name⟩, none, p⟩
  addGlobal (.assetSpec spec) "invalid spec"
  let utxos ← w.pickIssueUtxos (amounts.map fun _ => false) now
  let sealAt := issueSeal w.db.assets.length now
  let g ← w.issueGenesis .nia now
    ([ .global "spec" (.assetSpec spec) "invalid spec"
     , .global "terms" (.contractTerms terms) "invalid terms"
     , .global "issuedSupply" (.amount total.toUInt64) "invalid issuedSupply" ] ++
     (utxos.zip amounts).zipIdx.map fun ((t, a), i) =>
       .fungible "assetOwner" (sealAt i t) a.toUInt64)
  let (w, a) ← w.finalizeIssuance now g (utxos.zip (amounts.map (.fungible ·.toUInt64)))
    ⟨{ idx := 0, id := toString g.contractId, schema := .nia, addedAt := now, name
       ticker := some ticker, details := none, precision, initialSupply := total
       timestamp := now },
     none, none⟩
  return (w, w.assetNia a (some now))

/-- `issue_asset_cfa(name, details, precision, amounts, file_path)` on a file system: the file
(`file_details`) is copied into the media directory after the amounts are checked, and is the
media of the contract terms. -/
def issueAssetCfa (w : Wallet) (now : Nat) (name : String) (details : Option String)
    (precision : Nat) (amounts : List Nat) (filePath : Option String := none) :
    FsM (Wallet × AssetCFA) := do
  let total ← FsM.ofResult do
    w.checkSchemaSupport .cfa
    totalIssueAmount amounts
  let file ← filePath.mapM w.saveMediaFile
  let (utxos, c) ← FsM.ofResult do
    let p ← checkPrecision precision
    checkName name
    addGlobal (.name ⟨name⟩) "invalid name"
    if let some d := details then checkDetails d
    let utxos ← w.pickIssueUtxos (amounts.map fun _ => false) now
    let terms : ContractTerms := ⟨⟨""⟩, file.map (·.1)⟩
    let sealAt := issueSeal w.db.assets.length now
    let c ← w.issueContract .cfa now
      ([ .global "name" (.name ⟨name⟩) "invalid name"
       , .global "precision" (.precision p) "invalid precision"
       , .global "terms" (.contractTerms terms) "invalid terms"
       , .global "issuedSupply" (.amount total.toUInt64) "invalid issuedSupply" ] ++
       (details.map fun d =>
         BuilderStep.global "details" (.details ⟨d⟩) "invalid details").toList ++
       (utxos.zip amounts).zipIdx.map fun ((t, a), i) =>
         .fungible "assetOwner" (sealAt i t) a.toUInt64)
    pure (utxos, c)
  w.writeIssuedContract c
  FsM.ofResult do
    let g := c.genesis
    let (w, a) ← w.finalizeIssuance now g (utxos.zip (amounts.map (.fungible ·.toUInt64)))
      ⟨{ idx := 0, id := toString g.contractId, schema := .cfa, addedAt := now, name
         ticker := none, details, precision, initialSupply := total, timestamp := now },
       file.map (·.2), none⟩
    return (w, w.assetCfa a (some now))

/-- `issue_asset_uda(ticker, name, details, precision, media_file_path, attachments_file_paths)`
on a file system: one token, of the fixed index; after the UTXO is picked its media file, then each
attachment file in order (ids 0, 1, …) is read (`file_details`) and copied into the media
directory. -/
def issueAssetUda (w : Wallet) (now : Nat) (ticker name : String) (details : Option String)
    (precision : Nat) (mediaFilePath : Option String := none)
    (attachmentsFilePaths : List String := []) : FsM (Wallet × AssetUDA) := do
  let (p, t) ← FsM.ofResult do
    w.checkSchemaSupport .uda
    if attachmentsFilePaths.length > maxAttachments then
      throw (.invalidAttachments s!"no more than {maxAttachments} attachments are supported")
    if let some d := details then checkDetails d
    checkTicker ticker
    checkName name
    let p ← checkPrecision precision
    let utxos ← w.pickIssueUtxos [false] now
    pure (p, utxos.headD default)
  let media ← mediaFilePath.mapM w.saveMediaFile
  let attachments ← attachmentsFilePaths.zipIdx.mapM fun (f, i) => do
    return (i.toUInt8, (← w.saveMediaFile f).1)
  let td : TokenData :=
    { index := ⟨udaFixedIndex.toUInt32⟩, media := media.map (·.1), attachments }
  let c ← FsM.ofResult do
    let spec : AssetSpec := ⟨⟨ticker⟩, ⟨name⟩, details.map Details.mk, p⟩
    addGlobal (.assetSpec spec) "invalid spec"
    let sealAt := issueSeal w.db.assets.length now
    w.issueContract .uda now
      [ .global "spec" (.assetSpec spec) "invalid spec"
      , .global "terms" (.contractTerms terms) "invalid terms"
      , .data "assetOwner" (sealAt 0 t) (.allocation td.index 1)
      , .global "tokens" (.tokenData td) "invalid tokens" ]
  w.writeIssuedContract c
  FsM.ofResult do
    let g := c.genesis
    let tok := Token.ofTokenData w.mediaDir td
    let (w, a) ← w.finalizeIssuance now g [(t, .nonFungible)]
      ⟨{ idx := 0, id := toString g.contractId, schema := .uda, addedAt := now, name
         ticker := some ticker, details, precision, initialSupply := 1, timestamp := now },
       none, some tok⟩
    return (w, w.assetUda a (some (TokenLight.ofToken tok)) (some now))

/-- `issue_asset_ifa(...)`: issued amounts, inflation rights (max supply = issued
+ inflation), an optional reject list URL, link right and linked-from contract, whose checks
`skipContractChecks` skips. -/
def issueAssetIfa (w : Wallet) (now : Nat) (ticker name : String) (precision : Nat)
    (amounts inflationAmounts : List Nat) (rejectListUrl : Option String := none)
    (linkRight : Bool := false) (linkedFrom : Option String := none)
    (skipContractChecks : Bool := false) : Result (Wallet × AssetIFA) := do
  w.checkSchemaSupport .ifa
  let linkedFrom ← w.checkLinkedFromId linkedFrom skipContractChecks
  let issued ← totalIssueAmount amounts (allowEmpty := true)
  let infl ← totalInflationAmount inflationAmounts issued
  if issued == 0 && infl == 0 then throw .noIssuanceAmounts
  checkTicker ticker
  checkName name
  let p ← checkPrecision precision
  let spec : AssetSpec := ⟨⟨ticker⟩, ⟨name⟩, none, p⟩
  addGlobal (.assetSpec spec) "invalid spec"
  if let some u := rejectListUrl then
    checkRejectListUrl u
    addGlobal (.rejectListUrl ⟨u⟩) "invalid rejectListUrl"
  let utxos ← w.pickIssueUtxos (amounts.map (fun _ => false) ++ inflationAmounts.map (fun _ => true) ++
    (if linkRight then [true] else [])) now
  let assetU := utxos.take amounts.length
  let inflU := (utxos.drop amounts.length).take inflationAmounts.length
  let linkU := utxos.drop (amounts.length + inflationAmounts.length)
  let sealAt := issueSeal w.db.assets.length now
  let g ← w.issueGenesis .ifa now
    ([ .global "spec" (.assetSpec spec) "invalid spec"
     , .global "terms" (.contractTerms terms) "invalid terms"
     , .global "issuedSupply" (.amount issued.toUInt64) "invalid issuedSupply"
     , .global "maxSupply" (.amount (issued + infl).toUInt64) "invalid maxSupply" ] ++
     (rejectListUrl.map fun u =>
       BuilderStep.global "rejectListUrl" (.rejectListUrl ⟨u⟩) "invalid rejectListUrl").toList ++
     (assetU.zip amounts).zipIdx.map (fun ((t, a), i) =>
       .fungible "assetOwner" (sealAt i t) a.toUInt64) ++
     (inflU.zip inflationAmounts).zipIdx.map (fun ((t, a), i) =>
       .fungible "inflationAllowance" (sealAt (100 + i) t) a.toUInt64) ++
     linkU.zipIdx.map (fun (t, i) => .rights "linkRight" (sealAt (200 + i) t)
       "invalid link right") ++
     (linkedFrom.map fun l => BuilderStep.global "linkedFromContract"
       (linkedContractValue l w.knownContracts) "invalid global state data").toList)
  let allocs := assetU.zip (amounts.map (.fungible ·.toUInt64)) ++
    inflU.zip (inflationAmounts.map (.inflationRight ·.toUInt64)) ++ linkU.map (·, .linkRight)
  let (w, a) ← w.finalizeIssuance now g allocs
    ⟨{ idx := 0, id := toString g.contractId, schema := .ifa, addedAt := now, name
       ticker := some ticker, details := none, precision, initialSupply := issued
       maxSupply := some (issued + infl), knownCirculatingSupply := some issued, timestamp := now
       rejectList := rejectListUrl.map (.url ⟨·⟩), linkedFromContract := linkedFrom },
     none, none⟩
  return (w, w.assetIfa a (some now))

/-- `issue_asset_bfa(...)`: mint rights on empty UTXOs, the bridge contract, an
optional EVM reject list on the same chain, link right and linked-from contract, whose checks
`skipContractChecks` skips. -/
def issueAssetBfa (w : Wallet) (now : Nat) (ticker name : String) (precision : Nat) (mintRights : Nat)
    (chainId : Nat) (contractAddress : String) (rejectListAddress : Option String := none)
    (linkRight : Bool := false) (linkedFrom : Option String := none)
    (skipContractChecks : Bool := false) : Result (Wallet × AssetBFA) := do
  w.checkSchemaSupport .bfa
  let linkedFrom ← w.checkLinkedFromId linkedFrom skipContractChecks
  if mintRights == 0 then throw .noMintRights
  checkUnicodeTicker ticker
  let addr ← checkContractAddress contractAddress
  checkName name
  addGlobal (.name ⟨name⟩) "invalid name"
  let p ← checkPrecision precision
  let rl ← match rejectListAddress with
    | some a => (checkContractAddress a).map (some ·)
    | none => pure none
  let utxos ← w.pickIssueUtxos ((List.replicate mintRights true) ++ (if linkRight then [true] else []))
    now
  let mintU := utxos.take mintRights
  let linkU := utxos.drop mintRights
  let bridge : EvmContract := ⟨chainId.toUInt64, addr⟩
  let sealAt := issueSeal w.db.assets.length now
  let g ← w.issueGenesis .bfa now
    ([ .global "ticker" (.unicodeTicker ⟨ticker⟩) "invalid ticker"
     , .global "name" (.name ⟨name⟩) "invalid name"
     , .global "precision" (.precision p) "invalid precision"
     , .global "terms" (.contractTerms terms) "invalid terms"
     , .global "bridgeLocation" (.bridgeLocation (.evm bridge)) "invalid bridgeLocation" ] ++
     (rl.map fun a => BuilderStep.global "rejectList"
       (.rejectListLocation (.evm ⟨chainId.toUInt64, a⟩)) "invalid rejectList").toList ++
     mintU.zipIdx.map (fun (t, i) => .rights "mintRight" (sealAt i t)
       "invalid global state data") ++
     linkU.zipIdx.map (fun (t, i) => .rights "linkRight" (sealAt (200 + i) t)
       "invalid link right") ++
     (linkedFrom.map fun l => BuilderStep.global "linkedFromContract"
       (linkedContractValue l w.knownContracts) "invalid global state data").toList)
  let (w, a) ← w.finalizeIssuance now g
    (mintU.map (·, .mintRight) ++ linkU.map (·, .linkRight))
    ⟨{ idx := 0, id := toString g.contractId, schema := .bfa, addedAt := now, name
       ticker := some ticker, details := none, precision, initialSupply := 0, timestamp := now
       rejectList := rl.map fun a => .evm ⟨chainId.toUInt64, a⟩
       bridgeLocation := some (.evm bridge), linkedFromContract := linkedFrom }, none, none⟩
  return (w, w.assetBfa a (some now))

end Wallet

end Rgb.Lib
