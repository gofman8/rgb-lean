import Rgb.Lib.Issue
import Rgb.Lib.ProxyClient

/-!
# Receiving

A receiver creates a receive and hands its invoice to the sender:
* **blind**: the receiver picks one of its UTXOs and gives only the concealed seal
  (`utxob:`); the UTXO keeps a slot for the payment until it is paid or fails; one asking for a
  mint right of an asset picks a UTXO with none of the asset's mint rights, held or invoiced;
* **witness**: the receiver gives a colored address; the sender creates an output
  paying it in the witness transaction, and the state is sealed to that output.

The receive is recorded as an incoming transfer waiting for its counterparty.
Without transport endpoints the consignment is exchanged out of band. With
endpoints (`rpc://` or `rpcs://`) the invoice carries the public key of a fresh
operation key and is reserved on its RGB proxies (`invoice.prepare`), through
which the consignment then comes; a reusable invoice (quota above 1) takes that
many transfers.

The invoice is an `rgb:` invoice built as rgb-lib builds it (`create_receive_data`), written in
the wallets' codec (`Rgb.Lib.InvoiceCodec`), so `Invoice.new` reads it back; recipient ids are in
`Rgb.Lib.Recipient`.
-/

namespace Rgb.Lib

namespace Wallet

/-- Narrow the requested assignment for the asset's schema (rgb-lib's receive rule). -/
def narrowAssignment (schema : Option AssetSchema) (a : Assignment) : Result Assignment :=
  match a, schema with
  | .any, some s => .ok s.anyAssignment
  | .any, none => .ok .any
  | a, some s => if s.supportsAssignment a then .ok a else .error .invalidAssignment
  | .fungible n, none => .ok (.fungible n)
  | _, none => .error .invalidAssignment

/-- `check_transport_endpoints`: no empty string, at most `max`. -/
def checkTransportEndpoints (max : Nat) (eps : List String) : Result Unit := do
  if eps.any (·.isEmpty) then
    throw (.invalidTransportEndpoints "transport endpoints cannot be empty strings")
  if eps.length > max then
    throw (.invalidTransportEndpoints s!"library supports at max {max} transport endpoints")

/-- The proxy URL of each `rpc://` or `rpcs://` endpoint (`convert_transport_endpoints`). -/
def proxyUrls (eps : List String) : Result (List String) :=
  eps.mapM fun e => (·.endpoint) <$> TransportEndpoint.new e

/-- The state a receive's invoice asks for, from the requested assignment: an amount, void for a
right, none for a non-fungible token or any assignment. -/
def requestedState : Assignment → Option Rgb.Invoice.InvoiceState
  | .fungible n | .inflationRight n => some (.amount ⟨n⟩)
  | .linkRight | .mintRight => some .void
  | .nonFungible | .any => none

/-- The invoice of a receive (`create_receive_data`): the builder calls in rgb-lib's order; the
state from the requested assignment, the assignment name from the detected one. `internal` where
rgb-lib's `add_transports(..).unwrap()` panics (never after the endpoint checks). -/
def receiveInvoice (b : Rgb.Invoice.XChainNet Rgb.Invoice.Beneficiary)
    (contract : Option ContractId) (schema : Option AssetSchema) (endpoints : List String)
    (requested detected : Assignment) (expiration : Nat) (pk : String) (encryption : Encryption) :
    Result Rgb.Invoice.RgbInvoice := do
  let mut bl := Rgb.Invoice.RgbInvoiceBuilder.new b
  if let some s := schema then bl := bl.setSchema s.schema.schemaId
  if let some c := contract then bl := bl.setContract c
  if !endpoints.isEmpty then
    match bl.addTransports endpoints with
    | .ok x => bl := x
    | .error (_, e) => throw (.internal ("cannot add transport endpoints: " ++ e.message))
  bl := match requestedState requested with
    | some (.amount a) => bl.setAmountRaw a
    | some .void => bl.setVoid
    | _ => bl
  if let some n := detected.stateName? then bl := bl.setAssignmentName ⟨n⟩
  bl := (bl.setExpiryTimestamp expiration).setPublicKey ((Hex.toBytes? pk).getD [])
  return (bl.setEncryption encryption).finish

/-- Reserve an invoice on the proxies at `urls` (`invoice.prepare`, signed with the wallet's
authentication key for a proxy when it has one): the latest expiration plus retention grace
among those that took it. A proxy that does not answer is skipped. When a proxy refuses, those
before it keep the reservation (rgb-lib does not undo a call). -/
def reserveOnProxies (w : Wallet) (urls : List String) (invoiceId : String) (expiration : Nat)
    (pk : String) (quota : Nat) : Net Nat := do
  let world ← get
  -- `check_proxy` skips each proxy when no client can be built
  let servers := if world.clientBuildError.isSome then [] else
    urls.filterMap fun u => world.proxies.lookup u
  let (servers, deadline) :=
    Proxy.reserveInvoice servers invoiceId expiration pk quota w.proxyAuthKeys
  let keep (u : String) (s : Proxy.Server) : Proxy.Server := (servers.find? (·.url == u)).getD s
  set { world with proxies := world.proxies.map fun (u, s) => (u, keep u s) }
  Net.ofResult deadline

/-- What a receive creates before it is stored (`ReceiveDataInternal`). -/
structure ReceiveDataInternal where
  assetId : Option String
  /-- The requested assignment, narrowed by the schema (`detected_assignment`). -/
  assignment : Assignment
  policy : ReceiveAmountPolicy
  invoice : String
  recipientId : String
  /-- The proxy URLs of the invoice's endpoints. -/
  endpoints : List String
  createdAt : Nat
  expiration : Nat
  /-- A blind receive's seal. -/
  blindSeal : Option GraphSeal
  recipientType : RecipientTypeFull
  /-- A witness receive's script. -/
  script : Option Script
  operationSecretKey : String
  recipientPubkey : String
  encryption : Encryption
  retentionDeadline : Option Nat
  quota : Nat
  invoiceDeadline : Option Nat
  receiveDir : Option String
  address : Option String
  /-- Transfers of earlier witness receives on the address that start sharing their data. -/
  earlierToShare : List Nat
  deriving Repr, Inhabited

/-- `create_receive_data` (`blind_receive` when `witness = false`, else `witness_receive`), checks
in rgb-lib's order; a multisig wallet's new address comes from its hub. With transport endpoints the invoice is reserved on its proxies first: a
blind receive keeps their retention deadline, and a reusable invoice (`quota > 1`) gets an
invoice row live until that deadline plus the clock skew margin. A witness receive may reuse an
address the wallet revealed, unless an earlier witness receive on it used the out-of-band
exchange. The transfer keeps the receive amount policy, which needs a non-zero amount unless it is
`whatever`. A receive failing after a proxy took the reservation leaves it there. -/
def createReceiveData (w : Wallet) (witness : Bool) (assetId : Option String)
    (assignment : Assignment) (expiration : Nat) (endpoints : List String := [])
    (quota : Nat := 1) (online : Option Online := none) (address : Option String := none)
    (encryption : Option Encryption := none) (policy : ReceiveAmountPolicy := .whatever) :
    Net (Wallet × ReceiveDataInternal) := do
  let now ← Net.now
  let encryption := encryption.getD .required
  let outOfBand := endpoints.isEmpty
  if quota == 0 then throw (.invalidQuota "must be at least 1")
  if outOfBand && quota > 1 then
    throw (.invalidQuota "a reusable invoice requires transport endpoints")
  if address.isSome && !witness then
    throw (.unsupportedAddressReuse "only witness receives can reuse an address")
  if address.isSome && outOfBand then
    throw (.unsupportedAddressReuse
      "a witness receive reusing an address requires transport endpoints")
  -- a policy checking the received amount needs an amount to check it against
  if policy != .whatever && assignment.requestedAmount?.isNone then throw .noReceiveAmount
  if !witness && quota > w.maxUtxoAllocations then
    throw (.invalidQuota s!"a blind invoice can receive at most {w.maxUtxoAllocations} transfers")
  match online with
  | some o => Net.ofResult (w.checkOnline o)
  | none => if !outOfBand then throw .onlineNeeded
  let mut w := w
  let fresh ← if witness && address.isNone then some <$> w.newColoredAddressN else pure none
  let (beneficiary, recipientType, blindSeal, w') ← Net.ofResult (do
    if witness then
      match address with
      | some text =>
        -- `check_reused_address`: an address of the wallet's network, of its colored keychain
        let a ← (parseAddressStr text w.data.bitcoinNetwork).mapError fun
          | .invalidAddress d => .cannotReuseAddress s!"invalid address: {d}"
          | e => e
        if !w.isColored a then
          throw (.cannotReuseAddress "not an address of the wallet's colored keychain")
        if !((List.range w.coloredNext).any fun i => w.coloredScript i == a) then
          throw (.cannotReuseAddress "not revealed yet")
        pure (Beneficiary.witnessVout a, RecipientTypeFull.witness none, none, w)
      | none =>
        let (script, w1) := fresh.getD (w.newColoredAddress)
        pure (Beneficiary.witnessVout script, RecipientTypeFull.witness none, none, w1)
    else
      -- a UTXO holds at most one mint right of an asset: for a receive asking for one, the UTXOs
      -- holding one or with an unpaid invoice requesting one are left out
      let holders : List Outpoint := match assignment, assetId with
        | .mintRight, some aid => w.db.mintRightInvoiceUtxos aid ++
          ((w.unspents (some now)).filter fun (_, allocs, _) => allocs.any fun a =>
            a.held && a.assetId == some aid && a.assignment == .mintRight).map (·.1.outpoint)
        | _, _ => []
      let t ← w.getUtxo holders true (some (w.maxUtxoAllocations - quota)) (some now)
      let g := GraphSeal.ofOutpoint t.outpoint (now.toUInt64 * 7919 + t.idx.toUInt64)
      pure (Beneficiary.blindedSeal g.conceal, RecipientTypeFull.blind t.outpoint, some g, w) :
        Result _)
  w := w'
  -- `beneficiary_from_script_buf` panics for a script without an address payload
  let some ib := beneficiary.toInvoice? | throw (.internal "script without an address payload")
  let xb : Rgb.Invoice.XChainNet Rgb.Invoice.Beneficiary := ⟨w.chainNet, ib⟩
  let recipientId := Rgb.Invoice.XChainNet.showBeneficiary walletCodec xb
  -- `earlier_witness_receives_to_share`: the earlier witness receives on a reused address must
  -- not use the out-of-band exchange; those not sharing their data yet are marked to share it
  let earlier := w.db.transfers.filter fun t => t.recipientId == some recipientId &&
    (w.db.batchOfAssetTransfer? t.assetTransferIdx).any (·.incoming) &&
    (match t.recipientType with | some (.witness _) => true | _ => false)
  if address.isSome && earlier.any fun t => (w.db.endpointsOf t.idx).isEmpty then
    throw (.cannotReuseAddress "an earlier witness receive on it used the out-of-band exchange")
  let toShare := if address.isSome then (earlier.filter (·.receiveDir.isNone)).map (·.idx) else []
  let (schema, contract) ← Net.ofResult (match assetId with
    | some id => do
      let a ← w.asset? id
      -- `ContractId::from_str(..).expect(..)`
      let some c := walletCodec.contractId? id | throw (.internal "invalid contract ID")
      pure (some a.schema, some c)
    | none => pure (none, none))
  let urls ← Net.ofResult (if outOfBand then pure [] else do
    checkTransportEndpoints w.maxTransportEndpoints endpoints
    if endpoints.eraseDups.length != endpoints.length then
      throw (.invalidTransportEndpoints "no duplicate transport endpoints allowed")
    proxyUrls endpoints)
  let a ← Net.ofResult (narrowAssignment schema assignment)
  if expiration < now || expiration > now + maxExpirationSecs then throw .invalidExpiration
  let (sk, w1) := w.newOperationKey now
  w := w1
  let pk := sk.pk
  let inv ← Net.ofResult
    (receiveInvoice xb contract schema endpoints assignment a expiration pk encryption)
  let invoice := inv.display walletCodec
  let deadline ← if outOfBand then pure none else
    some <$> w.reserveOnProxies urls (ProxyCrypto.invoiceId recipientId pk) expiration pk quota
  let invoiceDeadline := if quota > 1 then deadline.map (· + proxyClockSkewMarginSecs) else none
  let receiveDir := if quota > 1 || address.isSome then
      some s!"{normalizeRecipientId recipientId}_{(pk.take 16).toString}"
    else none
  let address := match beneficiary with
    | .witnessVout s => some (w.addressOf s)
    | _ => none
  let script := match beneficiary with
    | .witnessVout s => some s
    | _ => none
  return (w, { assetId, assignment := a, policy, invoice, recipientId, endpoints := urls
               createdAt := now, expiration, blindSeal, recipientType, script
               operationSecretKey := sk.seed, recipientPubkey := pk, encryption
               retentionDeadline := if witness then none else deadline, quota, invoiceDeadline
               receiveDir, address, earlierToShare := toShare })

/-- `store_receive_transfer`: the batch transfer waiting for its counterparty, its asset transfer,
the earlier witness receives on the address made to share their data, the invoice row of a
reusable invoice, the transfer with its requested assignment, recipient and invoice, its proxy
endpoints, a blind receive's seal in the stash and a witness receive's pending script. Gives the
batch transfer's index. -/
def storeReceiveTransfer (w : Wallet) (d : ReceiveDataInternal) (minConfirmations : Nat) :
    Wallet × Nat := Id.run do
  let (bi, db) := w.db.freshBatch
  let (ati, db) := db.fresh
  let (ii, db) := if d.invoiceDeadline.isSome then db.fresh else (0, db)
  let (ti, db) := db.fresh
  let batch : DbBatchTransfer :=
    { idx := bi, status := .waitingCounterparty, createdAt := d.createdAt
      updatedAt := d.createdAt, expiration := some d.expiration, minConfirmations
      incoming := true, operationSecretKey := some d.operationSecretKey
      retentionDeadline := d.retentionDeadline }
  let tr : DbTransfer :=
    { idx := ti, assetTransferIdx := ati, requestedAssignment := some d.assignment
      recipientType := some d.recipientType, recipientId := some d.recipientId
      invoiceString := some d.invoice, recipientPubkey := some d.recipientPubkey
      recipientEncryption := d.encryption, invoiceIdx := d.invoiceDeadline.map fun _ => ii
      receiveDir := d.receiveDir, receiveAmountPolicy := some d.policy }
  let invoiceRow := d.invoiceDeadline.map fun dl =>
    ({ idx := ii, quota := d.quota, assetId := d.assetId, deadline := dl } : DbInvoice)
  -- the earlier receives keep their data in the directory named after the recipient id
  let share (t : DbTransfer) : DbTransfer :=
    if d.earlierToShare.contains t.idx then
      { t with receiveDir := some (normalizeRecipientId d.recipientId) }
    else t
  let db := { db with
    batchTransfers := db.batchTransfers ++ [batch]
    assetTransfers := db.assetTransfers ++ [⟨ati, true, bi, d.assetId, none⟩]
    invoices := db.invoices ++ invoiceRow.toList
    transfers := db.transfers.map share ++ [tr]
    endpoints := db.endpoints ++ d.endpoints.map (⟨ti, ·, .recipientProxy, false⟩)
    pendingWitnessScripts := match d.script with
      | some s => addScript db.pendingWitnessScripts s
      | none => db.pendingWitnessScripts }
  let stock := match d.blindSeal with
    | some g => w.stock.storeSecretSeal g
    | none => w.stock
  return ({ w with db, stock }, bi)

/-- Create a receive (`blind_receive` when `witness = false`, else `witness_receive`):
`createReceiveData`, then `storeReceiveTransfer`; a backup becomes required. -/
def receiveStep (w : Wallet) (witness : Bool) (assetId : Option String)
    (assignment : Assignment) (expiration : Nat) (endpoints : List String := [])
    (minConfirmations : Nat := 1) (quota : Nat := 1) (online : Option Online := none)
    (address : Option String := none) (encryption : Option Encryption := none)
    (policy : ReceiveAmountPolicy := .whatever) : Net (Wallet × ReceiveData) := do
  let (w, d) ← w.createReceiveData witness assetId assignment expiration endpoints quota online
    address encryption policy
  let (w, bi) := w.storeReceiveTransfer d minConfirmations
  return (w.updateBackupInfo (← Net.now), ⟨d.invoice, d.recipientId, d.expiration, bi,
    d.recipientPubkey, d.address⟩)

/-- `receiveStep` on a world: the wallet, the world and the receive data; on an error only the
error (the world it leaves, reservations included, is the step's). -/
def receive (w : Wallet) (world : World) (witness : Bool) (assetId : Option String)
    (assignment : Assignment) (expiration : Nat) (endpoints : List String := [])
    (minConfirmations : Nat := 1) (quota : Nat := 1) (online : Option Online := none)
    (address : Option String := none) (encryption : Option Encryption := none)
    (policy : ReceiveAmountPolicy := .whatever) : Result (Wallet × World × ReceiveData) :=
  match (w.receiveStep witness assetId assignment expiration endpoints minConfirmations quota
      online address encryption policy).exec world with
  | (.ok (w, d), world) => .ok (w, world, d)
  | (.error e, _) => .error e

/-- `blind_receive`. -/
def blindReceive (w : Wallet) (world : World) (assetId : Option String) (a : Assignment)
    (expiration : Nat) (endpoints : List String := []) (minConfirmations : Nat := 1)
    (online : Option Online := none) (encryption : Option Encryption := none) (quota : Nat := 1)
    (policy : ReceiveAmountPolicy := .whatever) : Result (Wallet × World × ReceiveData) :=
  w.receive world false assetId a expiration endpoints minConfirmations quota online none encryption
    policy

/-- `witness_receive`. -/
def witnessReceive (w : Wallet) (world : World) (assetId : Option String) (a : Assignment)
    (expiration : Nat) (endpoints : List String := []) (minConfirmations : Nat := 1)
    (online : Option Online := none) (encryption : Option Encryption := none) (quota : Nat := 1)
    (address : Option String := none) (policy : ReceiveAmountPolicy := .whatever) :
    Result (Wallet × World × ReceiveData) :=
  w.receive world true assetId a expiration endpoints minConfirmations quota online address
    encryption policy

end Wallet

end Rgb.Lib
