import Rgb.Lib.ProxyCrypto
import Rgb.Lib.InvoiceCodec

/-!
# Recipients

What a recipient id names, and a recipient of a send as the sender keeps it from `send_begin` to
`send_end` (`LocalRecipient`).

A recipient id is the text of an invoice beneficiary with its chain prefix, in the wallets'
codec (`walletCodec`): `<chain prefix>:utxob:<seal>` or `<chain prefix>:wvout:<output>`. A
recipient with transport endpoints is a proxy recipient: its invoice carries the public key of its
operation key and its expiration; one without exchanges the consignment out of band.
-/

namespace Rgb.Lib

/-- What a recipient id names. -/
inductive Beneficiary where
  | blindedSeal (s : SecretSeal)
  | witnessVout (s : Script)
  deriving DecidableEq, Repr, Inhabited

namespace Beneficiary

/-- The invoice beneficiary (`beneficiary_from_script_buf`: no internal key); none for a script
without an address payload. -/
def toInvoice? : Beneficiary → Option Rgb.Invoice.Beneficiary
  | .blindedSeal s => some (.blindedSeal s)
  | .witnessVout s => s.pay2Vout?.map (.witnessVout · none)

/-- The wallet beneficiary of an invoice beneficiary: the seal, or the output's script (the
internal key is not kept). -/
def ofInvoice : Rgb.Invoice.Beneficiary → Beneficiary
  | .blindedSeal s => .blindedSeal s
  | .witnessVout p _ => .witnessVout p.script

/-- Recipient id (`XChainNet::<Beneficiary>::to_string`) in the wallets' codec; none for a
script without an address payload. -/
def recipientId? (b : Beneficiary) (net : ChainNet) : Option String :=
  b.toInvoice?.map fun ib => Rgb.Invoice.XChainNet.showBeneficiary walletCodec ⟨net, ib⟩

/-- Read a recipient id (`XChainNet::<Beneficiary>::from_str`); any error is
`invalidRecipientId`. A Liquid prefix is read: a send refuses it as not the wallet's network
(`parse_recipient`). -/
def parse (id : String) : Result (ChainNet × Beneficiary) :=
  match Rgb.Invoice.XChainNet.parseBeneficiary walletCodec id with
  | .ok b => .ok (b.chainNet, ofInvoice b.inner)
  | .error _ => .error .invalidRecipientId

end Beneficiary

/-- `script_buf_from_recipient_id`: the script of a witness output, none for a concealed seal. -/
def scriptBufFromRecipientId (id : String) : Result (Option Script) := do
  match (← Beneficiary.parse id).2 with
  | .witnessVout s => return some s
  | .blindedSeal _ => return none

/-- `recipient_id_from_script_buf`; `internal` where rgb-lib panics (no address payload). -/
def recipientIdFromScriptBuf (s : Script) (network : BitcoinNetwork) : Result String :=
  match (Beneficiary.witnessVout s).recipientId? network.chainNet with
  | some id => .ok id
  | none => .error (.internal "script without an address payload")

/-- A transport endpoint of a recipient (`LocalTransportEndpoint`). -/
structure LocalTransportEndpoint where
  /-- The proxy's HTTP URL (`TransportEndpoint::new` of the invoice's `rpc://` text). -/
  endpoint : String
  /-- The proxy answered `check_proxy` at `send_begin`. -/
  usable : Bool := false
  /-- The consignment was posted there. -/
  used : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A recipient after its checks (`LocalRecipient`). -/
structure LocalRecipient where
  recipientId : String
  beneficiary : Beneficiary
  assignment : Assignment
  /-- Witness output index (witness recipients). -/
  vout : Option Nat := none
  amountSat : Nat := 0
  blinding : UInt64 := 0
  /-- Empty for an out-of-band recipient. -/
  endpoints : List LocalTransportEndpoint := []
  /-- Hex public key of the recipient's operation key (proxy recipients). -/
  publicKey : Option String := none
  encryption : Encryption := .required
  invoiceExpiration : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- `proxy_ids`: the invoice id and the id of this operation's transfer to it. -/
def LocalRecipient.proxyIds (r : LocalRecipient) (senderPk : String) : String × String :=
  let iid := ProxyCrypto.invoiceId r.recipientId (r.publicKey.getD "")
  (iid, ProxyCrypto.transferId iid senderPk)

end Rgb.Lib
