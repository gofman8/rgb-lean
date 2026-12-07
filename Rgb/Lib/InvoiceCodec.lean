import Rgb.Invoice.Invoice

/-!
# The wallets' invoice codec

The ids an invoice and a recipient id hold, written as the wallets write them (`walletCodec`):
one symbolic text per id, made of URI-safe characters, that reads back to the same id.

* a contract id is `rgb:` and the eight hex digits of the asset id (`assetIdContract`);
* a schema id of rgb-lib's five schemas is its Baid64 text, with an optional `rgb:sch:` and its
  mnemonic;
* a concealed seal is `utxob:` and the hex of its digest's text;
* a witness output is `wvout:` and the hex of its address type byte and its symbolic hash or key.

The model keeps no address type for external scripts (`Script.other`), so they have no witness
output: `Script.pay2Vout?` is none for them, where rgb-lib reads every standard script.
-/

namespace Rgb.Lib

open Rgb.Invoice (IdCodec Pay2Vout Pay2VoutError)

/-- The text of a digest: its tag, `|`, its data. -/
def digestText (d : Digest) : String := d.tag ++ "|" ++ d.data

/-- The digest of `digestText` text: split at the first `|`; none without one. -/
def digestOfText? (t : String) : Option Digest :=
  (Rgb.Invoice.splitOnce t "|").map fun (tag, data) => ⟨tag, data⟩

/-- A digest as the hex of its text. -/
def digestHex (d : Digest) : String := Hex.ofBytes (Bytes.ofString (digestText d))

/-- The digest of `digestHex` text. -/
def digestOfHex? (s : String) : Option Digest :=
  ((Hex.toBytes? s).bind fun b => String.fromUTF8? ⟨b.toArray⟩).bind digestOfText?

/-- `rsplit_once(':')` of Baid64: the text before and after the last `:`. -/
def splitLastColon (s : String) : Option (String × String) :=
  match s.splitOn ":" with
  | [] | [_] => none
  | parts => some (":".intercalate parts.dropLast, parts.getLast!)

/-- The `{:-#}` text of an asset schema's id: `schemaIdString` without `rgb:sch:` and mnemonic. -/
def AssetSchema.bareSchemaId (a : AssetSchema) : String :=
  let s := (a.schemaIdString.drop 8).toString
  ((Rgb.Invoice.splitOnce s "#").map (·.1)).getD s

/-- The mnemonic of an asset schema's id. -/
def AssetSchema.schemaMnemonic (a : AssetSchema) : String :=
  ((Rgb.Invoice.splitOnce a.schemaIdString "#").map (·.2)).getD ""

/-- `ContractId::from_str`, as the text of the id read: an optional `rgb:`, dashes dropped, then
eight lower-case hex digits (the text of a model id). -/
def contractIdText? (s : String) : Option String :=
  let body := if s.startsWith "rgb:" then (s.drop 4).toString else s
  let body := String.ofList (body.toList.filter (· != '-'))
  if body.length == 8 && body.all Hex.isLowerDigit then some ("rgb:" ++ body) else none

/-- `ContractId::from_str`: the contract id holds the asset id text (`assetIdContract`). -/
def contractIdOfText? (s : String) : Option ContractId := (contractIdText? s).map assetIdContract

/-- `SchemaId::from_str`: an optional `rgb:sch:`, the Baid64 text of one of rgb-lib's five
schemas, then optionally `#` and its mnemonic. -/
def schemaIdOfText? (s : String) : Option SchemaId :=
  let body := if s.startsWith "rgb:sch:" then (s.drop 8).toString else s
  let (bare, mnemonic) := match Rgb.Invoice.splitOnce body "#" with
    | some (b, m) => (b, some m)
    | none => (body, none)
  let ok (a : AssetSchema) : Bool :=
    a.bareSchemaId == bare && mnemonic.all (· == a.schemaMnemonic)
  (AssetSchema.all.find? ok).map (·.schema.schemaId)

/-- `SecretSeal::from_str`: `utxob:` and the hex of a digest's text. -/
def walletSeal? (s : String) : Option SecretSeal :=
  match splitLastColon s with
  | some ("utxob", body) => (digestOfHex? body).map (⟨·⟩)
  | _ => none

/-- The hash or key of an address payload. -/
def payloadBody : Rgb.Invoice.AddressPayload → Bytes
  | .pkh h | .sh h | .wpkh h | .wsh h => h
  | .tr k => k.bytes

/-- The address type byte, then every byte of the symbolic hash or key. -/
def voutPayload (p : Pay2Vout) : Bytes := Pay2Vout.typeByte p.payload :: payloadBody p.payload

/-- `Pay2Vout::from_str`: a prefix before the last `:` must be `wvout` (`InvalidHri`), the rest
the hex of a type byte and a non-empty body (`InvalidLen`), the type 1 to 5 (`InvalidPayload`). -/
def walletVout? (s : String) : Except String Pay2Vout :=
  let body : Option String := match splitLastColon s with
    | some ("wvout", b) => some b
    | some _ => none
    | none => some s
  match body with
  | none => .error s!"invalid human-readable prefix in {s} (wvout is expected)."
  | some b => match Hex.toBytes? b with
    | some (t :: body@(_ :: _)) => match t.toNat with
      | 1 => .ok ⟨.pkh body⟩ | 2 => .ok ⟨.sh body⟩ | 3 => .ok ⟨.wpkh body⟩
      | 4 => .ok ⟨.wsh body⟩ | 5 => .ok ⟨.tr ⟨body⟩⟩
      | _ => .error ("invalid Baid64 payload - " ++ (Pay2VoutError.invalidAddressType t).message)
    | _ => .error s!"invalid length of identifier {s}."

/-- `AddressPayload::from_script`: a wallet key's output holds the key's symbolic name or digest
text; `OP_RETURN` and external scripts (no address type kept) have none. -/
def _root_.Rgb.Script.pay2Vout? : Script → Option Pay2Vout
  | .p2wpkh k => some ⟨.wpkh (Bytes.ofString k)⟩
  | .p2tr d => some ⟨.tr ⟨Bytes.ofString (digestText d)⟩⟩
  | .opReturn _ | .other _ => none

/-- `Pay2Vout::to_script`: the inverse of `Script.pay2Vout?` on wallet payloads; any other
payload is an external script named by its kind and hex (`pkh:…`, `sh:…`, `wpkh:…`, …). -/
def _root_.Rgb.Invoice.Pay2Vout.script (p : Pay2Vout) : Script :=
  let ext (kind : String) := Script.other (kind ++ ":" ++ Hex.ofBytes (payloadBody p.payload))
  match p.payload with
  | .pkh _ => ext "pkh"
  | .sh _ => ext "sh"
  | .wsh _ => ext "wsh"
  | .wpkh b => match String.fromUTF8? ⟨b.toArray⟩ with
    | some k => .p2wpkh k
    | none => ext "wpkh"
  | .tr k => match (String.fromUTF8? ⟨k.bytes.toArray⟩).bind digestOfText? with
    | some d => .p2tr d
    | none => ext "tr"

/-- The codec of the wallets' invoices and recipient ids. -/
def walletCodec : IdCodec where
  contractId? := contractIdOfText?
  showContractId c := linkedContractText c.d
  schemaId? := schemaIdOfText?
  showSchemaId sid := ((AssetSchema.ofSchemaId? sid).map (·.bareSchemaId)).getD (digestHex sid.d)
  showSchemaIdFull sid :=
    ((AssetSchema.ofSchemaId? sid).map (·.schemaIdString)).getD ("rgb:sch:" ++ digestHex sid.d)
  secretSeal? := walletSeal?
  showSecretSeal ss := "utxob:" ++ digestHex ss.d
  pay2vout? := walletVout?
  showPay2Vout p := "wvout:" ++ Hex.ofBytes (voutPayload p)
  xOnlyValid b := b.length == 32

end Rgb.Lib
