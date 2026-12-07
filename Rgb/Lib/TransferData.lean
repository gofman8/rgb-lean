import Rgb.Lib.Recipient
import Rgb.Ops.Stock

/-!
# Transfer data

What a `_begin` prepares for its `_end`: the operation's directory (`transfers/<txid>`) with its
unsigned transaction, fascia and `transfer_data.txt`, kept as a `PendingOp`. A multisig wallet
posts it to the hub as the operation's data (`InfoBatchTransfer`).
-/

namespace Rgb.Lib

/-- The main transition of an operation (`MainTransition`). -/
inductive MainTransition where
  | transfer
  | inflate
  /-- Burn `amount`, with an optional reason. -/
  | burn (amount : Nat) (reason : Option Bytes)
  | link (linkedTo : String)
  /-- A mint whose lock has to be included before bridge block `beforeBlock`. -/
  | mint (beforeBlock : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The kind the operation's asset transfers record (`transition_type`). -/
def MainTransition.kind : MainTransition → TypeOfTransition
  | .transfer => .transfer
  | .inflate => .inflate
  | .burn .. => .burn
  | .link _ => .link
  | .mint _ => .mint

/-- An outgoing operation prepared by a `_begin` (the `transfers/<txid>` directory with its
`transfer_data.txt`). -/
structure PendingOp where
  txid : Txid
  /-- The unsigned witness transaction (`unsigned.psbt`). -/
  tx : Tx
  /-- The signed one a send's end writes (`signed.tx`). -/
  signedTx : Option Tx := none
  /-- Present for RGB operations. -/
  fascia : Option Fascia := none
  main : MainTransition := .transfer
  donation : Bool := false
  minConfirmations : Nat := 1
  expiration : Option Nat := none
  /-- Recipients per asset, in asset id order: one entry per asset of the operation. -/
  recipients : List (String × List LocalRecipient) := []
  /-- Where proxy recipients post their ACK (`rpc://` text, as given). -/
  senderTransportEndpoint : Option String := none
  /-- Seed of the operation key; none for an operation with no counterparty. -/
  operationSecretKey : Option String := none
  createdAt : Nat := 0
  /-- Allocations each asset's transitions spend, by outpoint (`assignments_spent`). -/
  spent : List (String × Outpoint × Assignment) := []
  /-- Each asset's change by destination, `none` the bitcoin change (`change_destinations`). -/
  changes : List (String × Assignment × Option Outpoint) := []
  /-- Allocations moved along by transitions of their own, from and to (`extra_allocations`). -/
  extra : List (String × Outpoint × Assignment × Option Outpoint) := []
  /-- The bitcoin change output: its vout and sats (`btc_change`). -/
  btcChange : Option (Nat × Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- The kind of the operation's main transition. -/
def PendingOp.kind (op : PendingOp) : TypeOfTransition := op.main.kind

/-- The entropy of the operation's MPC commitment (`InfoBatchTransfer.entropy`). -/
def PendingOp.entropy (op : PendingOp) : UInt64 :=
  (op.fascia.bind (·.sealWitness.mpcBlock.entropy)).getD 0

/-- Whether the operation has transfers, all with main transition `t` (`is_operation`). -/
def PendingOp.isOperation (op : PendingOp) (t : TypeOfTransition) : Bool :=
  !op.recipients.isEmpty && op.kind == t

end Rgb.Lib
