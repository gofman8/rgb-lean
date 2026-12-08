import Rgb.Examples.Mint
import Rgb.Examples.Operations2

/-!
# Invoices from receives, read back by payers

The wallets' codec (`walletCodec`) and the recipient ids it writes; the invoice a receive builds
for every schema and requested assignment, read back by `Invoice.new`; endpoint order,
encryption, rights and Liquid; the recipient a payer makes from an invoice and its sends,
mints and expirations; recipient ids and scripts (rgb-lib `blind_receive.rs`,
`witness_receive.rs`, `send.rs` and the test helpers).
-/

namespace Rgb.Examples.ReceiveInvoiceScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Examples.ProxyTransferScenario

/-- What `Invoice.new` reads from an invoice text. -/
def dataOfText (s : String) : Option InvoiceData :=
  (Invoice.new walletCodec s).toOption.map (·.invoiceData)

/-- What `Invoice.new` reads from a receive's invoice. -/
def invData (d : ReceiveData) : Option InvoiceData := dataOfText d.invoice

/-- The recipient a payer makes from a receive's invoice. -/
def payTo (d : ReceiveData) (a : Option Assignment := none)
    (wd : Option WitnessData := none) : Recipient :=
  ((invData d).map fun i => i.recipient (a.getD i.assignment) wd).getD default

/-! ## Codec -/

-- a contract id is `rgb:` and eight lower-case hex digits; dashes are dropped
#guard (walletCodec.contractId? "rgb:0123abcd").map walletCodec.showContractId
  == some "rgb:0123abcd"
#guard (walletCodec.contractId? "0123-abcd").map walletCodec.showContractId == some "rgb:0123abcd"
#guard (walletCodec.contractId? "rgb:0123ABCD").isNone && (walletCodec.contractId? "rgb:inv").isNone
-- a genesis contract id shows as its asset id
def genesisId : ContractId := ⟨Digest.of "genesis" ["x"]⟩
#guard walletCodec.showContractId genesisId == toString genesisId
-- every schema id reads back from its bare and its full text, with its own mnemonic only
#guard AssetSchema.all.all fun a =>
  walletCodec.schemaId? a.bareSchemaId == some a.schema.schemaId &&
  walletCodec.schemaId? a.schemaIdString == some a.schema.schemaId &&
  walletCodec.showSchemaIdFull a.schema.schemaId == a.schemaIdString &&
  walletCodec.schemaId? (a.bareSchemaId ++ "#other-words") == none
-- a CFA schema id with `Y` changed to `Z` is no schema id (blind_receive.rs:998-1003)
def cfaMod : String := AssetSchema.cfa.bareSchemaId.replace "Y" "Z"
#guard (Invoice.new walletCodec s!"rgb:~/{cfaMod}/~/{invoice.recipientId}").map (·.invoiceString)
  == .error (.invalidInvoice "invalid schema JgqK5hJX9ZBT4osCV7VcW_iLTcA5csUCnLzvaKTTrNZ.")
-- SHA-256 (FIPS 180-4 vectors) and the Baid64 text and mnemonic of rgb-lib's schema ids
#guard Hex.ofBytes (Baid64.sha256 []) ==
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
  Hex.ofBytes (Baid64.sha256 "abc".toUTF8.data.toList) ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
  Hex.ofBytes (Baid64.sha256 (List.replicate 1000 97)) ==
    "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
#guard AssetSchema.all.all fun a =>
  (Baid64.decode? a.bareSchemaId).map (Baid64.display "rgb:sch") == some a.schemaIdString
/-- A schema id rgb-lib does not know (rgb-invoicing's tests). -/
def otherSchema : String := "XvmU3d4_nQQ8S7oagbXi07x5vjMm7P~ERukQNX6SC4M"
/-- An invoice for any amount of schema `sid` to Bob's blind receive. -/
def withSchema (sid : String) : String := s!"rgb:~/{sid}/~/{invoice.recipientId}"
-- a well-formed schema id rgb-lib does not know, with its prefix and mnemonic or with its
-- checksum embedded, reads as its bytes, shown with its mnemonic; another mnemonic is no id
#guard [s!"rgb:sch:{otherSchema}#ladder-ecology-civil",
    "XvmU3d4_nQQ8S7oagbXi07x5vjMm7P~ERukQNX6SC4PD5uap"].all fun t =>
  (walletCodec.schemaId? t).map walletCodec.showSchemaIdFull ==
    some s!"rgb:sch:{otherSchema}#ladder-ecology-civil"
#guard walletCodec.schemaId? s!"{otherSchema}#academy-academy-academy" == none
-- an invoice naming it: the schema is unknown (rgb-lib's `AssetSchema::try_from`)
#guard ["XvmU3d4_nQQ8S7oagbXi07x5vjMm7P~ERukQNX6SC4PD5uap", otherSchema].all fun sid =>
  (Invoice.new walletCodec (withSchema sid)).map (·.invoiceString) ==
    .error (.unknownRgbSchema s!"rgb:sch:{otherSchema}#ladder-ecology-civil")
-- a text that does not decode is no schema id: a character outside the alphabet
#guard (Invoice.new walletCodec (withSchema s!"{otherSchema.dropEnd 1}+")).map (·.invoiceString)
  == .error (.invalidInvoice s!"invalid schema {otherSchema.dropEnd 1}+.")

/-! ## Recipient ids -/

-- a blind receive's and a witness receive's ids (blind_receive.rs:362, witness_receive.rs:86)
#guard RecipientInfo.new walletCodec invoice.recipientId
  == .ok ⟨invoice.recipientId, .blind, .regtest⟩
#guard RecipientInfo.new walletCodec rw.2.2.recipientId
  == .ok ⟨rw.2.2.recipientId, .witness, .regtest⟩
#guard (Beneficiary.parse rw.2.2.recipientId).map (·.2) == .ok (.witnessVout addrW)
-- an internal key is read and not kept
#guard Beneficiary.parse (rw.2.2.recipientId ++ "+" ++ String.ofList (List.replicate 64 'a'))
  == Beneficiary.parse rw.2.2.recipientId
-- a segwit key's output round trips on another network
def wpkhB : Beneficiary := .witnessVout (.p2wpkh "fp/colored/3")
#guard (wpkhB.recipientId? .bitcoinTestnet4).map Beneficiary.parse
  == some (.ok (.bitcoinTestnet4, wpkhB))
-- `OP_RETURN` and external scripts have no address payload
#guard (Script.opReturn none).pay2Vout?.isNone && (Script.other "x").pay2Vout?.isNone
#guard Rgb.Invoice.Pay2Vout.script ⟨.pkh (List.replicate 20 1)⟩
  == .other ("pkh:" ++ Hex.ofBytes (List.replicate 20 1))
-- the `utxob:` and `wvout:` prefixes are optional, as in Baid64
#guard Beneficiary.parse ("bcrt:" ++ (invoice.recipientId.drop 11).toString)
  == Beneficiary.parse invoice.recipientId
#guard Beneficiary.parse ("bcrt:" ++ (rw.2.2.recipientId.drop 11).toString)
  == Beneficiary.parse rw.2.2.recipientId
-- a witness output's payload is no seal, under `utxob:` too
def voutHex : String := (rw.2.2.recipientId.drop 11).toString
#guard (Rgb.Invoice.XChainNet.parseBeneficiary walletCodec ("bcrt:utxob:" ++ voutHex)).map
    (·.chainNet)
  == .error (.beneficiary s!"invalid human-readable prefix in utxob:{voutHex} (wvout is expected).")
-- any error is an invalid recipient id
#guard Beneficiary.parse "bcrt:utxob:zz" == .error .invalidRecipientId
-- the seal is tried first, then the witness output, whose error the parser keeps
#guard (Rgb.Invoice.XChainNet.parseBeneficiary walletCodec "bcrt:utxob:zz").map (·.chainNet)
  == .error (.beneficiary "invalid human-readable prefix in utxob:zz (wvout is expected).")
#guard (Rgb.Invoice.XChainNet.parseBeneficiary walletCodec "bcrt:wvout:zz").map (·.chainNet)
  == .error (.beneficiary "invalid length of identifier wvout:zz.")
#guard (Rgb.Invoice.XChainNet.parseBeneficiary walletCodec "bcrt:wvout:06").map (·.chainNet)
  == .error (.beneficiary "invalid length of identifier wvout:06.")
#guard (Rgb.Invoice.XChainNet.parseBeneficiary walletCodec "bcrt:wvout:0661").map (·.chainNet)
  == .error (.beneficiary "invalid Baid64 payload - unexpected address type byte 0x06.")

/-! ## Recipient ids and scripts (send.rs:7766-7794) -/

#guard ((recipientIdFromScriptBuf (bob1.vanillaScript 0) .regtest).bind scriptBufFromRecipientId)
  == .ok (some (bob1.vanillaScript 0))
#guard recipientIdFromScriptBuf addrW .regtest == .ok rw.2.2.recipientId
#guard scriptBufFromRecipientId invoice.recipientId == .ok none
#guard scriptBufFromRecipientId "" == .error .invalidRecipientId
#guard recipientIdFromScriptBuf (.opReturn none) .regtest
  == .error (.internal "script without an address payload")
-- a P2PKH, a P2SH and a P2WSH recipient id go to an external script and back
#guard ["01" ++ Hex.ofBytes (List.replicate 20 0xab), "02" ++ Hex.ofBytes (List.replicate 20 0xcd),
    "04" ++ Hex.ofBytes (List.replicate 32 0xef)].all fun body =>
  let rid := "bcrt:wvout:" ++ body
  ((scriptBufFromRecipientId rid).bind fun s => match s with
    | some s => recipientIdFromScriptBuf s .regtest
    | none => .error .invalidRecipientId) == .ok rid
-- an external script with another text has no address payload
#guard (Script.other "pkh:zz").pay2Vout?.isNone && (Script.other "wpkh:6b").pay2Vout?.isNone

/-! ## The builder -/

/-- `expected_receive_assignment` of rgb-lib's tests (helpers.rs:773-792). -/
def expectedReceiveAssignment (s : Option AssetSchema) (a : Assignment) : Option Assignment :=
  match s, a with
  | none, .fungible _ | none, .any => some a
  | none, _ => none
  | some .nia, .any | some .cfa, .any => some (.fungible 0)
  | some .uda, .any => some .nonFungible
  | some .ifa, .any | some .bfa, .any => some .any
  | some s, a => if s.supportsAssignment a then some a else none

/-- No asset, then an asset of each schema. -/
def schemas : List (Option AssetSchema) := none :: AssetSchema.all.map some
/-- Every assignment kind, with an amount where it has one. -/
def requests : List Assignment :=
  [.fungible 66, .nonFungible, .inflationRight 66, .linkRight, .mintRight, .any]

/-- Bob's witness beneficiary on regtest. -/
def bobXb : Rgb.Invoice.XChainNet Rgb.Invoice.Beneficiary :=
  ⟨.bitcoinRegtest, (Beneficiary.witnessVout addrW).toInvoice?.getD (.blindedSeal default)⟩
def rid : String := Rgb.Invoice.XChainNet.showBeneficiary walletCodec bobXb
def aid0 : String := "rgb:0123abcd"

/-- The invoice text a receive builds for `s` and `a` (after the receive's assignment check). -/
def built (s : Option AssetSchema) (a : Assignment) (eps : List String := [endpoint])
    (enc : Encryption := .required) (xb := bobXb) : Result String := do
  let d ← Wallet.narrowAssignment s a
  let i ← Wallet.receiveInvoice xb (s.map fun _ => assetIdContract aid0) s eps a d exp
    inv1.publicKey enc
  return i.display walletCodec

/-- Schema, asset id and assignment read back from a built invoice. -/
def readBack (s : Option AssetSchema) (a : Assignment) :
    Result (Option AssetSchema × Option String × Assignment) := do
  let i ← Invoice.new walletCodec (← built s a)
  return (i.invoiceData.assetSchema, i.invoiceData.assetId, i.invoiceData.assignment)

-- every pair is refused or reads back the expected assignment (helpers.rs:807-858)
#guard schemas.all fun s => requests.all fun a =>
  readBack s a == match expectedReceiveAssignment s a with
    | some d => .ok (s, s.map fun _ => aid0, d)
    | none => .error .invalidAssignment
#guard (schemas.flatMap fun s => requests.filter fun a => (readBack s a).toOption.isSome).length
  == 16
-- texts: query parameters in their fixed order, endpoints in the given order
#guard built (some .nia) .any [endpoint, "rpcs://other.test"] .optional == .ok
  (s!"{aid0}/{AssetSchema.nia.bareSchemaId}/~/{rid}?assignment_name=assetOwner&expiry={exp}" ++
    s!"&pk={inv1.publicKey}&enc=1&endpoints=rpc://proxy.test/json-rpc,rpcs://other.test")
#guard built (some .bfa) .mintRight [endpoint] .unsupported == .ok
  (s!"{aid0}/{AssetSchema.bfa.bareSchemaId}//{rid}?assignment_name=mintRight&expiry={exp}" ++
    s!"&pk={inv1.publicKey}&enc=0&endpoints=rpc://proxy.test/json-rpc")
#guard built none (.fungible 0) == .ok
  (s!"rgb:~/~/aa/{rid}?assignment_name=assetOwner&expiry={exp}&pk={inv1.publicKey}" ++
    "&endpoints=rpc://proxy.test/json-rpc")
-- an endpoint holding `,` reads back as two transports: the invoice is refused
#guard ((built none (.fungible 5) ["rpc://a,b"]).bind (Invoice.new walletCodec)).map
    (·.invoiceString)
  == .error (.invalidInvoice "invalid query parameter invalid transport b..")
-- other characters are percent-encoded and read back
#guard ((built none (.fungible 5) ["rpc://h/a b#c"]).toOption.bind dataOfText).map
    (·.transportEndpoints) == some ["rpc://h/a b#c"]
-- the builder panics on a text that is no transport (the receive's endpoint checks come first)
#guard built none (.fungible 5) ["bad"]
  == .error (.internal "cannot add transport endpoints: invalid transport bad.")
-- a Liquid beneficiary (blind_receive.rs:685-691)
#guard ((built none (.fungible 5) (xb := { bobXb with chainNet := .liquidTestnet })).bind
    (Invoice.new walletCodec)).map (·.invoiceString) == .error (.unsupportedLayer1 "liquid")

/-! ## Receives of wallets -/

-- Bob's out-of-band invoice (blind_receive.rs:126-141)
#guard invoice.invoice ==
  s!"rgb:~/~/{(Rgb.Invoice.Amount.mk 600).display}/{invoice.recipientId}" ++
    s!"?assignment_name=assetOwner&expiry={world2.now + 86400}&pk={invoice.publicKey}"
def bobInvoiceData : InvoiceData :=
  { recipientId := invoice.recipientId
    assetSchema := none
    assetId := none
    assignment := .fungible 600
    assignmentName := some "assetOwner"
    network := .regtest
    expirationTimestamp := some (world2.now + 86400)
    transportEndpoints := []
    publicKey := some invoice.publicKey
    encryption := .required
    unknownQueryParams := [] }
#guard invData invoice == some bobInvoiceData

/-- Alice with an asset of each schema: her NIA and BFA assets, then UDA, CFA and IFA ones on
new UTXOs. -/
def fiveU : Wallet × World × Nat :=
  (MintScenario.aliceM.createUtxos MintScenario.wm0 MintScenario.aliceMO false).toOption.get!
def fiveW : World := fiveU.2.1
def fiveD : Wallet × AssetUDA :=
  ((fiveU.1.issueAssetUda (fiveW.now + 1) "NFT" "Unique" none 0).exec {}).1.toOption.get!
def fiveC : Wallet × AssetCFA :=
  ((fiveD.1.issueAssetCfa (fiveW.now + 2) "Collectible" none 0 [100]).exec {}).1.toOption.get!
def fiveI : Wallet × AssetIFA :=
  (fiveC.1.issueAssetIfa (fiveW.now + 3) "INF" "Inflatable" 0 [100] [50]
    (linkRight := true)).toOption.get!
def fiveSchemas : Wallet := fiveI.1
def assetOf : AssetSchema → String
  | .nia => usdt
  | .uda => fiveD.2.assetId
  | .cfa => fiveC.2.assetId
  | .ifa => fiveI.2.assetId
  | .bfa => MintScenario.bfa
#guard let l := fiveSchemas.listAssets
  [l.nia.map (·.length), l.uda.map (·.length), l.cfa.map (·.length), l.ifa.map (·.length),
   l.bfa.map (·.length)] == List.replicate 5 (some 1)

/-- A witness receive of `a` for `s`: invoice data and the transfer's requested assignment. -/
def walletReceive (s : Option AssetSchema) (a : Assignment) :
    Result (Option AssetSchema × Option String × Assignment × Option Assignment) := do
  let (w, _, d) ← fiveSchemas.witnessReceive fiveW (s.map assetOf) a (fiveW.now + 86400)
  let i ← Invoice.new walletCodec d.invoice
  let t := w.db.transfers.find? (·.recipientId == some d.recipientId)
  return (i.invoiceData.assetSchema, i.invoiceData.assetId, i.invoiceData.assignment,
    t.bind (·.requestedAssignment))

-- the matrix through the wallet (blind_receive.rs:391, witness_receive.rs:116)
#guard schemas.all fun s => requests.all fun a =>
  walletReceive s a == match expectedReceiveAssignment s a with
    | some d => .ok (s, s.map assetOf, d, some d)
    | none => .error .invalidAssignment
-- rights are asked for with void state
#guard [(AssetSchema.bfa, Assignment.mintRight), (.ifa, .linkRight)].all fun (s, a) =>
  ((fiveSchemas.witnessReceive fiveW (some (assetOf s)) a (fiveW.now + 86400)).bind fun r =>
    (Rgb.Invoice.RgbInvoice.parse walletCodec r.2.2.invoice).mapError
      (Error.invalidInvoice ·.message)).map (·.assignmentState) == .ok (some .void)
-- a blind receive names the asset's schema (blind_receive.rs:13-107)
#guard AssetSchema.all.all fun s =>
  ((fiveSchemas.blindReceive fiveW (some (assetOf s)) .any (fiveW.now + 86400)).toOption.bind
    fun r => invData r.2.2).map (·.assetSchema) == some (some s)
/-- Bob with the transport endpoint limit raised to 3, as rgb-lib's tests raise it. -/
def bobMany : Wallet := { bob1 with maxTransportEndpoints := 3 }
-- the endpoints keep their order; the unreachable one is skipped
#guard [[endpoint, "rpcs://other.test"], ["rpcs://other.test", endpoint]].all fun eps =>
  ((bobMany.blindReceive wp none (.fungible 5) exp eps (online := some bobO)).toOption.bind
    fun r => invData r.2.2).map (·.transportEndpoints) == some eps
-- an asset id that is no contract id panics (offline.rs:1464)
def renamed : Wallet :=
  { alice4u with db := { alice4u.db with assets := alice4u.db.assets.map fun a =>
      if a.id == usdt then { a with id := "rgb:x" } else a } }
#guard (renamed.witnessReceive world1 (some "rgb:x") (.fungible 5) (world1.now + 86400)).map
    (·.2.2.invoice) == .error (.internal "invalid contract ID")

/-! ## Payers -/

-- the recipient read from Bob's invoice makes the same send as the hand-made one
#guard (alice5.sendBegin world2 aliceO [(usdt, [payTo invoice])] false 1 1 (world2.now + 3600)).map
    (·.2.txid) == .ok begun.2.txid
-- rgb-lib's tests copy the same fields (helpers.rs:506-534)
#guard payTo inv1 == toBobP
#guard payTo rw.2.2 (wd := some ⟨1000, none⟩) == toBobW
#guard payTo rU.2.2 == { toProxy rU.2.2 600 with encryption := .unsupported }
-- an open invoice: the payer picks the amount
def openR : Wallet × World × ReceiveData :=
  (bobDone.1.blindReceive world3 (some usdt) .any (world3.now + 86400)).toOption.get!
#guard (invData openR.2.2).map (·.assignment) == some (.fungible 0)
#guard (alice5.sendBegin world2 aliceO [(usdt, [payTo openR.2.2])] false 1 1
    (world2.now + 3600)).map (·.2.txid) == .error .invalidAmountZero
#guard ((alice5.sendBegin world2 aliceO [(usdt, [payTo openR.2.2 (some (.fungible 100))])] false 1
    1 (world2.now + 3600)).toOption.isSome)
-- an IFA invoice for any assignment cannot be paid as it is
def ifaR : Wallet × World × ReceiveData :=
  (IfaOperations.a1.blindReceive IfaOperations.w0 (some IfaOperations.inf) .any
    (IfaOperations.w0.now + 86400)).toOption.get!
#guard (invData ifaR.2.2).map (·.assignment) == some .any
#guard (IfaOperations.a1.sendBegin IfaOperations.w0 IfaOperations.o
    [(IfaOperations.inf, [payTo ifaR.2.2])] false 1 1 (IfaOperations.w0.now + 3600)).map
    (·.2.txid) == .error .invalidAssignment
-- a mint recipient has no expiration: the payer drops the invoice's (online.rs:7175-7183)
#guard MintScenario.beginError (MintScenario.mintBy MintScenario.aliceM MintScenario.wm1
    (payTo MintScenario.inv) 80)
  == some (.invalidRecipientData "a mint recipient cannot have an expiration")
#guard { payTo MintScenario.inv with expirationTimestamp := none }
  == MintScenario.toMint MintScenario.inv 500

/-! ## Expiry read as `i64` (online.rs:7187-7197) -/

/-- Bob's proxy invoice with expiry `e`. -/
def withExpiry (e : Int) : String :=
  match Rgb.Invoice.RgbInvoice.parse walletCodec inv1.invoice with
  | .ok i => { i with expiry := some e }.display walletCodec
  | .error _ => ""
/-- The recipient a payer makes from that invoice. -/
def payExpiry (e : Int) : Recipient :=
  ((dataOfText (withExpiry e)).map (·.recipient)).getD default
-- a negative expiry wraps to `u64`, which the send reads back as negative
#guard (dataOfText (withExpiry (-1))).map (·.expirationTimestamp)
  == some (some 18446744073709551615)
#guard (aliceBegin alice5 wR [payExpiry (-1)]).map (·.2.txid) == .error .invoiceExpired
#guard (aliceBegin alice5 wR [payExpiry (2 ^ 63 - 1)]).map (·.2.txid) == .error .invalidExpiration
#guard ((aliceBegin alice5 wR [payExpiry exp]).toOption.isSome)

-- every wallet state of this file keeps the wallet invariants but the hand-made one whose asset
-- transfers name an asset id no asset row has
#guard brokenStates scenario_wallets% == [("renamed", ["references"])]
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.ReceiveInvoiceScenario
