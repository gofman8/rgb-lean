import Rgb.Lib.Receive
import Rgb.Lib.NoWallet
import Rgb.Ops.Builder

/-!
# Sending

`send_begin` checks the recipients, selects inputs per asset in asset id order (a UTXO
selected for one asset counts for the next ones), builds the witness transaction (output 0
`OP_RETURN`, then one output per witness recipient, then bitcoin change to a colored address)
and colors it: per asset, the states on its inputs that count towards what it needs are spent
by one transition per assignment type, paying the recipients with the change back to the wallet;
every other state on a spent output moves to change by a transition of its own. Each allocation
of the change takes a slot of a change destination: the bitcoin change output, then UTXOs with
room, one mint right of an asset at most on each. The bundles are committed in the `OP_RETURN`
output. An asset with a reject list then checks the inputs it spends against it: when the list
rejects some, they are left out and the selection runs again with what the asset needs increased by
their state; the list is read once per operation. `send_end` takes the signed transaction, builds
one consignment per asset for the recipients, and either broadcasts at once (donation) or waits
for the recipients' ACK.

Each send gets a fresh operation key. A proxy recipient (one with transport
endpoints) names its proxies, the public key of its own operation key and its
invoice expiration. `send_begin` checks that a proxy answers for it and that its
invoice can take the transfer (`invoice.check`); a witness seal to it is blinded
with the blinding both keys derive. Unless it is a donation, `send_end` registers
the operation on the sender proxy (`ack.prepare`) with the signed transaction
encrypted for each proxy recipient, then posts each consignment, encrypted for its
recipient, to the first recipient proxy that takes it.

Model simplification: signing returns the unsigned transaction.
-/

namespace Rgb.Lib

namespace Wallet

/-- Operation expiration (`check_operation_expiration`): at least 300 s and at most ten years ahead. -/
def checkOperationExpiration (now e : Nat) : Result Unit :=
  if e < now + proxyClockSkewMarginSecs || e > now + maxExpirationSecs then .error .invalidExpiration
  else .ok ()

/-- `u64 as i64`: the value modulo 2^64 in two's complement. -/
def u64AsI64 (n : Nat) : Int :=
  let m : Nat := n % 2 ^ 64
  if m < 2 ^ 63 then (m : Int) else (m : Int) - 2 ^ 64

/-- Recipient checks (`parse_recipient`), in order. A proxy recipient's witness seal is blinded
with the blinding the operation key and the recipient's key derive; an out-of-band one takes the
given blinding or a fresh one; a multisig wallet refuses one. A mint recipient has no expiration:
a mint expires by its lock. -/
def parseRecipient (w : Wallet) (now : Nat) (schema : AssetSchema) (r : Recipient) (vout i : Nat)
    (opKey : ProxyCrypto.SecretKey) (mint : Bool := false) : Result LocalRecipient := do
  if !schema.supportsAssignment r.assignment then throw .invalidAssignment
  if r.assignment == .fungible 0 || r.assignment == .inflationRight 0 then throw .invalidAmountZero
  let (net, b) ← Beneficiary.parse r.recipientId
  if net != w.chainNet then throw .invalidRecipientNetwork
  let (endpoints, publicKey, invoiceExpiration) ← (do
    if r.transportEndpoints.isEmpty then
      -- a multisig wallet exchanges no consignment out of band
      if !w.supportsOutOfBand then throw .unsupportedTransportType
      pure ([], none, none) else
    checkTransportEndpoints w.maxTransportEndpoints r.transportEndpoints
    let urls ← proxyUrls r.transportEndpoints
    let some pkHex := r.publicKey | throw (.invalidPubkey "missing recipient public key")
    let some pk := Hex.toBytes? pkHex
      | throw (.invalidPubkey "recipient public key is not valid hex")
    if pk.length != 32 then throw (.invalidPubkey "invalid Ed25519 public key length")
    let eps := urls.map ({ endpoint := · })
    if mint then
      if r.expirationTimestamp.isSome then
        throw (.invalidRecipientData "a mint recipient cannot have an expiration")
      return (eps, some (Hex.ofBytes pk), none)
    let some e := r.expirationTimestamp
      | throw (.invalidRecipientData "missing invoice expiration")
    let e := u64AsI64 e
    if e ≤ now then throw .invoiceExpired
    if e > now + maxExpirationSecs then throw .invalidExpiration
    pure (eps, some (Hex.ofBytes pk), some e.toNat) :
    Result (List LocalTransportEndpoint × Option String × Option Nat))
  let lr : LocalRecipient := { recipientId := r.recipientId, beneficiary := b
                               assignment := r.assignment, endpoints, publicKey
                               encryption := r.encryption, invoiceExpiration }
  match b with
  | .blindedSeal _ =>
    if r.witnessData.isSome then
      throw (.invalidRecipientData "cannot provide witness data for a blinded recipient")
    return lr
  | .witnessVout _ =>
    let some wd := r.witnessData
      | throw (.invalidRecipientData "missing witness data for a witness recipient")
    let blinding ← match publicKey with
      | none => pure (wd.blinding.getD (now.toUInt64 * 31 + i.toUInt64))
      | some pk =>
        if wd.blinding.isSome then
          throw (.invalidRecipientData
            "cannot provide a blinding for a witness recipient with transport endpoints")
        pure (ProxyCrypto.deriveShared opKey pk).sealBlinding
    return { lr with vout := some vout, amountSat := wd.amountSat, blinding }

/-- The proxy URLs among the recipients' endpoints that answer `check_proxy`, each asked once. -/
def usableEndpoints (world : World) (lrs : List LocalRecipient) : List String :=
  ((lrs.flatMap (·.endpoints)).map (·.endpoint)).eraseDups.filter fun u =>
    (ProxyClient.checkProxyIn world u) matches .ok _

/-- Mark the recipient's endpoints among `usable` as usable. -/
def _root_.Rgb.Lib.LocalRecipient.markUsable (lr : LocalRecipient) (usable : List String) :
    LocalRecipient :=
  { lr with endpoints := lr.endpoints.map fun e => { e with usable := usable.contains e.endpoint } }

/-- The seal paying a recipient (`get_beneficiary_seal`): its concealed seal, or its witness
output with the recipient's blinding. -/
def _root_.Rgb.Lib.LocalRecipient.builderSeal (lr : LocalRecipient) : BuilderSeal GraphSeal :=
  match lr.beneficiary, lr.vout with
  | .blindedSeal sec, _ => .concealed sec
  | .witnessVout _, some v => .revealed (GraphSeal.witnessVout v.toUInt32 lr.blinding)
  | .witnessVout _, none => .concealed default

/-- `check_recipients_transport_endpoints`: a proxy recipient needs a usable endpoint. -/
def checkUsableEndpoints (lrs : List LocalRecipient) : Result Unit :=
  if lrs.any fun lr => !lr.endpoints.isEmpty && !lr.endpoints.any (·.usable) then
    .error (.invalidTransportEndpoints "no valid transport endpoints")
  else .ok ()

/-- UTXOs an RGB operation may spend (`get_input_unspents`). -/
def inputUnspents (w : Wallet) (now : Option Nat := none) :
    List (DbTxo × List LocalRgbAllocation) :=
  ((w.unspents now).filter fun (t, allocs, pb) =>
    t.exists_ && !t.pendingWitness && pb == 0 && !w.db.reservedColored.contains t.outpoint &&
    !(allocs.any fun a => a.incoming && a.status.isPending) &&
    !(allocs.any fun a => !a.incoming && (a.status == .initiated || a.status == .waitingCounterparty))).map
    fun (t, a, _) => (t, a)

/-! ## Input selection -/

/-- Add `n` allocations and `x` of amount to the entry of `id` (a new entry when missing). -/
def addCount (l : List (String × Nat × Nat)) (id : String) (n x : Nat) :
    List (String × Nat × Nat) :=
  if l.any (·.1 == id) then l.map fun (i, a, b) => if i == id then (i, a + n, b + x) else (i, a, b)
  else l ++ [(id, n, x)]

/-- Per asset, the number and the total amount of the allocations a UTXO holds
(`held_allocations`); those of an asset not known yet are left out. -/
def heldByAsset (l : List LocalRgbAllocation) : List (String × Nat × Nat) :=
  l.foldl (fun acc a => match a.assetId with
    | some id => if a.held then addCount acc id 1 a.assignment.mainAmount else acc
    | none => acc) []

/-- The UTXOs selected for an operation (`SelectedInputs`), with per asset the number and the
total amount of the allocations they hold. -/
structure SelectedInputs where
  outpoints : List Outpoint := []
  allocations : List (String × Nat × Nat) := []
  deriving Repr, Inhabited

/-- `SelectedInputs::select`: a UTXO selected already stays selected; another one is selected
unless an asset's allocations would go past `max` or its amount past `u64::MAX`. -/
def SelectedInputs.select (s : SelectedInputs) (o : Outpoint) (l : List LocalRgbAllocation)
    (max : Nat) : Option SelectedInputs :=
  if s.outpoints.contains o then some s else
  let held := heldByAsset l
  let fits := held.all fun (id, n, x) =>
    let (sn, sx) := (s.allocations.lookup id).getD (0, 0)
    sn + n ≤ max && sx + x ≤ Bound.u64
  if !fits then none else
  some { outpoints := s.outpoints ++ [o]
         allocations := held.foldl (fun acc (id, n, x) => addCount acc id n x) s.allocations }

/-- The inputs selected for an asset and the assignments they hold (`AssetSpend`). -/
structure AssetSpend where
  inputs : List DbTxo := []
  collected : AssignmentsCollection := {}
  deriving Repr, Inhabited

/-- `max_input_allocations`: the allocations of an asset the inputs of an operation can hold; one
fewer for a burn, whose split adds an entry to the bundle's input map. -/
def maxInputAllocations (kind : TypeOfTransition) : Nat :=
  if kind == .burn then maxUtxoAssetAllocations - 1 else maxUtxoAssetAllocations

/-- A pass of `select_rgb_inputs` over the candidates in their order, stopping once the need is
covered; also tells whether a UTXO was skipped for its allocations. -/
def selectPass (assetId : String) (need : AssignmentsCollection)
    (cands : List (DbTxo × List LocalRgbAllocation)) (sel : SelectedInputs) (max : Nat) :
    AssetSpend × SelectedInputs × Bool := Id.run do
  let mut spend : AssetSpend := {}
  let mut sel := sel
  let mut skipped := false
  for (t, l) in cands do
    let mine := l.filter fun a => a.assetId == some assetId && a.status == .settled
    if mine.isEmpty then continue
    let got := spend.collected
    let has (p : Assignment → Bool) : Bool := mine.any (p ·.assignment)
    let isInflation (a : Assignment) : Bool := match a with
      | .inflationRight _ => true
      | _ => false
    let needed := (got.fungible < need.fungible && has (·.isFungible)) ||
      (!got.nonFungible && need.nonFungible && has (· == .nonFungible)) ||
      (got.inflation < need.inflation && has isInflation) ||
      (!got.link && need.link && has (· == .linkRight)) ||
      (got.mint < need.mint && has (· == .mintRight))
    if !needed then continue
    match sel.select t.outpoint l max with
    | none => skipped := true
    | some s =>
      sel := s
      spend := { inputs := spend.inputs ++ [t]
                 collected := mine.foldl (fun c a => c.add a.assignment) got }
      if spend.collected.enough need then break
  return (spend, sel, skipped)

/-- Select the UTXOs holding settled allocations of the asset that cover the need
(`select_rgb_inputs`), sharing `sel` with the other assets of the operation: a UTXO selected for
one of them counts for this one too. Candidates are sorted by the asset's inflation amount when
inflation is needed, then stably by its main amount when an amount is needed, else they keep
their order. A UTXO that would take an asset past `max` allocations or `u64::MAX` is skipped;
when that leaves the need uncovered the selection starts again from the largest UTXOs. -/
def selectInputs (assetId : String) (need : AssignmentsCollection)
    (cands : List (DbTxo × List LocalRgbAllocation)) (sel : SelectedInputs := {})
    (max : Nat := maxUtxoAssetAllocations) : Result (AssetSpend × SelectedInputs) := do
  let sum (amount : Assignment → Nat) (l : List LocalRgbAllocation) : Nat :=
    ((l.filter fun a => a.assetId == some assetId && a.status == .settled).map
      (amount ·.assignment)).sum
  let byInflation := if need.inflation > 0 then
      cands.mergeSort fun a b => sum (·.inflationAmount) a.2 ≤ sum (·.inflationAmount) b.2
    else cands
  let sorted := if need.fungible > 0 then
      byInflation.mergeSort fun a b => sum (·.mainAmount) a.2 ≤ sum (·.mainAmount) b.2
    else byInflation
  let (spend, sel', skipped) := selectPass assetId need sorted sel max
  let (spend, sel') := if skipped && !spend.collected.enough need then
      let (s, x, _) := selectPass assetId need sorted.reverse sel max
      (s, x)
    else (spend, sel')
  if !spend.collected.enough need then throw (.insufficientAssignments assetId spend.collected)
  return (spend, sel')

/-- State allocated on a UTXO in the stash, for one contract. -/
def stashState (w : Wallet) (cid : ContractId) (o : Outpoint) : List (Opout × AllocatedState) :=
  (w.stock.allocationsAt cid [o]).map fun (_, op, st) => (op, st)

def contractIdOf? (w : Wallet) (assetId : String) : Option ContractId :=
  (w.stock.geneses.find? fun g => toString g.contractId == assetId).map (·.contractId)

/-- The wallet assignment of a stash state. -/
def assignmentOf (o : Opout) (st : AllocatedState) : Assignment :=
  match st with
  | .amount v => if o.ty == Schemas.osInflation then .inflationRight v else .fungible v
  | .data _ => .nonFungible
  | .void => if o.ty == Schemas.osMint then .mintRight else .linkRight

/-- The amount of a state, 0 for one that is not an amount (`state_amount`). -/
def stateAmount : AllocatedState → Nat
  | .amount v => v.toNat
  | _ => 0

/-- `add_opout_state`: add a stash state of assignment type `ty`. -/
def _root_.Rgb.Lib.AssignmentsCollection.addState (c : AssignmentsCollection) (ty : AssignmentType)
    (st : AllocatedState) : AssignmentsCollection :=
  match st with
  | .amount v =>
    if ty == Schemas.osAsset then { c with fungible := c.fungible + v.toNat }
    else if ty == Schemas.osInflation then { c with inflation := c.inflation + v.toNat } else c
  | .data _ => { c with nonFungible := true }
  | .void =>
    if ty == Schemas.osLink then { c with link := true }
    else if ty == Schemas.osMint then { c with mint := c.mint + 1 } else c

/-- `opout_contributes`: a stash state of assignment type `ty` still counts towards `need`. -/
def _root_.Rgb.Lib.AssignmentsCollection.contributes (c : AssignmentsCollection)
    (ty : AssignmentType) (st : AllocatedState) (need : AssignmentsCollection) : Bool :=
  match st with
  | .amount _ =>
    if ty == Schemas.osAsset then need.fungible > c.fungible
    else if ty == Schemas.osInflation then need.inflation > c.inflation else false
  | .data _ => need.nonFungible && !c.nonFungible
  | .void =>
    if ty == Schemas.osLink then need.link && !c.link
    else if ty == Schemas.osMint then need.mint > c.mint else false

/-! ## Change slots -/

/-- What a change destination holds or takes of an asset (`ChangeSlotAsset`): allocations,
amount, and whether one is a mint right or an unpaid invoice requests one. -/
structure SlotAsset where
  num : Nat := 0
  amount : Nat := 0
  mintRight : Bool := false
  deriving Repr, Inhabited

/-- Change the entry of `id`, starting from an empty one when missing. -/
def updSlotAsset (l : List (String × SlotAsset)) (id : String) (f : SlotAsset → SlotAsset) :
    List (String × SlotAsset) :=
  if l.any (·.1 == id) then l.map fun (i, x) => if i == id then (i, f x) else (i, x)
  else l ++ [(id, f {})]

/-- A destination of an operation's change with the allocations it can still take
(`ChangeSlot`); `none` is the bitcoin change output. -/
structure ChangeSlot where
  dest : Option Outpoint
  free : Nat
  assets : List (String × SlotAsset) := []
  deriving Repr, Inhabited

/-- The destinations of an operation's change in order of preference (`ChangeSlots`). -/
structure ChangeSlots where
  slots : List ChangeSlot := []
  /-- Most allocations of an asset a destination can hold. -/
  maxAsset : Nat := maxUtxoAssetAllocations
  /-- The assets whose unpaid invoices requesting a mint right are accounted for. -/
  mintRightInvoices : List String := []
  deriving Repr, Inhabited

/-- `ChangeSlots::new`: the bitcoin change output, if any, takes `max` allocations; each UTXO
takes what its held allocations and unpaid invoices leave of `max`, a full one none. -/
def ChangeSlots.new (btcChange : Bool) (utxos : List (DbTxo × List LocalRgbAllocation × Nat))
    (max maxAsset : Nat) : ChangeSlots :=
  let held (a : LocalRgbAllocation) (acc : List (String × SlotAsset)) := match a.assetId with
    | none => acc
    | some id => updSlotAsset acc id fun x =>
      { num := x.num + 1, amount := x.amount + a.assignment.mainAmount
        mintRight := x.mintRight || a.assignment == .mintRight }
  let ofUtxo (u : DbTxo × List LocalRgbAllocation × Nat) : Option ChangeSlot :=
    let hs := u.2.1.filter (·.held)
    let free := max - (hs.length + u.2.2)
    if free == 0 then none
    else some { dest := some u.1.outpoint, free, assets := hs.foldl (fun acc a => held a acc) [] }
  { slots := (if btcChange then [{ dest := none, free := max }] else []) ++ utxos.filterMap ofUtxo
    maxAsset }

/-- `ChangeSlots::take`: the first destination with a free slot where the asset stays within its
allocations, `u64::MAX` and one mint right; the slot is taken. -/
def ChangeSlots.take (cs : ChangeSlots) (assetId : String) (amount : Nat) (mintRight : Bool) :
    Option (Option Outpoint × ChangeSlots) :=
  let fits (s : ChangeSlot) : Bool :=
    let x := (s.assets.lookup assetId).getD {}
    s.free > 0 && x.num < cs.maxAsset && x.amount + amount ≤ Bound.u64 &&
      !(mintRight && x.mintRight)
  match cs.slots.findIdx? fits with
  | none => none
  | some i =>
    let s := cs.slots[i]!
    let s' := { s with free := s.free - 1, assets := updSlotAsset s.assets assetId fun x =>
      { num := x.num + 1, amount := x.amount + amount, mintRight := x.mintRight || mintRight } }
    some (s.dest, { cs with slots := cs.slots.set i s' })

/-- `add_mint_right_invoices`: the UTXOs with an unpaid invoice requesting a mint right of the
asset take no other one. -/
def ChangeSlots.addMintRightInvoices (cs : ChangeSlots) (assetId : String) (utxos : List Outpoint) :
    ChangeSlots :=
  let mark (s : ChangeSlot) : ChangeSlot :=
    if s.dest.any utxos.contains then
      { s with assets := updSlotAsset s.assets assetId fun x => { x with mintRight := true } }
    else s
  { cs with slots := cs.slots.map mark, mintRightInvoices := cs.mintRightInvoices ++ [assetId] }

/-- `take_change_seal`: the destination of one allocation of the change, the unpaid invoices
requesting a mint right of the asset counted from its first mint right. -/
def takeChangeSlot (w : Wallet) (cs : ChangeSlots) (assetId : String) (amount : Nat)
    (mintRight : Bool) : Result (Option Outpoint × ChangeSlots) :=
  let cs := if mintRight && !cs.mintRightInvoices.contains assetId then
      cs.addMintRightInvoices assetId (w.db.mintRightInvoiceUtxos assetId)
    else cs
  match cs.take assetId amount mintRight with
  | some r => .ok r
  | none => .error .insufficientAllocationSlots

/-- `get_change_utxos`: the UTXOs that can take an operation's change, its inputs and the UTXOs
reserved by pending operations left out: empty ones first, then those due to receive
allocations, then the others, each by fewest slots taken. -/
def changeUtxos (w : Wallet) (inputs : List Outpoint) (now : Option Nat) :
    List (DbTxo × List LocalRgbAllocation × Nat) :=
  let rank (l : List LocalRgbAllocation) : Nat :=
    if l.isEmpty then 0 else if l.any (·.future) then 1 else 2
  let key (u : DbTxo × List LocalRgbAllocation × Nat) : Nat × Nat :=
    (rank u.2.1, u.2.1.length + u.2.2)
  (w.availableAllocations (inputs ++ w.db.reservedColored) (some Bound.u32) now).mergeSort
    fun a b => (key a).1 < (key b).1 || ((key a).1 == (key b).1 && (key a).2 ≤ (key b).2)

/-! ## Coloring -/

/-- One asset of an operation (`InfoAssetTransfer`): its contract, its recipients, the inputs
selected for it and what it needs. -/
structure AssetPlan where
  assetId : String
  cid : ContractId
  recipients : List LocalRecipient
  inputs : List Outpoint
  /-- What the operation needs (`original_assignments_needed`). -/
  need : AssignmentsCollection
  /-- `need` and the state of the inputs found rejected (`assignments_needed`). -/
  needed : AssignmentsCollection := need
  deriving Repr, Inhabited

/-- The transition moving one assignment type the main transition does not (`SideTransfer`);
`split` is the output of a burn's split that the burn spends, with its amount. -/
structure SideTransfer where
  inputs : List (Opout × AllocatedState) := []
  outputs : List (BuilderSeal GraphSeal × AllocatedState) := []
  split : Option (GraphSeal × Nat) := none
  deriving Repr, Inhabited

/-- Change the side transfer of type `ty`, starting from an empty one when missing. -/
def updSide (l : List (AssignmentType × SideTransfer)) (ty : AssignmentType)
    (f : SideTransfer → SideTransfer) : List (AssignmentType × SideTransfer) :=
  if l.any (·.1 == ty) then l.map fun (t, s) => if t == ty then (t, f s) else (t, s)
  else l ++ [(ty, f {})]

/-- Add a state to the group of contract `cid`, a new group at the end when missing. -/
def addExtraState (l : List (ContractId × List (Outpoint × Opout × AllocatedState)))
    (cid : ContractId) (e : Outpoint × Opout × AllocatedState) :
    List (ContractId × List (Outpoint × Opout × AllocatedState)) :=
  if l.any (·.1 == cid) then l.map fun (c, es) => if c == cid then (c, es ++ [e]) else (c, es)
  else l ++ [(cid, [e])]

/-- What coloring an operation gives: the transitions by contract and, for its rows, the
allocations each asset spends, each asset's change and the allocations moved along. -/
structure Colored where
  bundles : List (ContractId × List Transition) := []
  spent : List (String × Outpoint × Assignment) := []
  changes : List (String × Assignment × Option Outpoint) := []
  extra : List (String × Outpoint × Assignment × Option Outpoint) := []
  /-- The opouts each contract's transitions spend, with their states (`input_opouts`). -/
  inputs : List (ContractId × Opout × AllocatedState) := []
  deriving Repr, Inhabited

/-- A stash error as rgb-lib reports it (`From<StockError>`): a witness the resolver does not
resolve is an indexer error, anything else is internal. -/
def stockError : StockError → Error
  | .witnessUnresolved t e => .indexer s!"cannot resolve witness {t}: {e.message}"
  | e => .internal s!"Stock err: {reprStr e}"

/-- The SPV proofs of the session's indexer (`spv_resolver`): none while it does not answer. -/
def spvResolver (w : Wallet) (world : World) : SpvResolver := fun t =>
  match w.indexerView world with
  | .ok ix => ix.chain.spvResolver t
  | .error e => .error (.resolverIssue none (reprStr e))

/-- A builder call as rgb-lib reports its failure: a stash error by `stockError`, a builder error
as `internal` (`From<BuilderError>`), a panic as `internal` with its message. -/
def built {α : Type} : Built α → Result α
  | .ok a => .ok a
  | .error (.stock e) => .error (stockError e)
  | .error (.error e) => .error (.internal e.message)
  | .error (.panic msg) => .error (.internal msg)

/-- `add_or_side_output`: the main transition's builder `b` assigns `st` of type `ty` to `s` when
it can assign the type (the flag tells it did), else the side transfer of the type takes it. -/
def addOrSide (b : TransitionBuilder) (mainOuts : List AssignmentType)
    (sides : List (AssignmentType × SideTransfer)) (ty : AssignmentType)
    (s : BuilderSeal GraphSeal) (st : AllocatedState) :
    Result (TransitionBuilder × Bool × List (AssignmentType × SideTransfer)) := do
  if mainOuts.contains ty then return (← built (b.addOwnedStateRaw ty s st), true, sides)
  return (b, false, updSide sides ty fun x => { x with outputs := x.outputs ++ [(s, st)] })

/-- Color an operation's witness transaction `tx` (`prepare_rgb_psbt`). Per asset, the states of
its contract on the inputs selected for it, smaller amounts first, are spent while they count
towards `needed` (with the mint rights of `need`), unless `rejected`; they must cover `need`. The
main transition spends and assigns the types it takes, a transition of each other type's default
type the rest. Each allocation of the change takes a change slot; a burn's change first splits its
inputs, the burn spending the split output, sealed on the first input.
The states left on the transaction's inputs, of an asset on inputs selected for another one or
of any other contract, move to change by a transition each, which no consignment carries.
Transition builders (`Ops.Builder`) make every transition, each type's assignments sorted by
seal. -/
def colorOperation (w : Wallet) (now : Nat) (tx : Tx) (btcChange : Option Nat)
    (main : MainTransition) (plans : List AssetPlan) (rejected : List Opout := []) :
    Result Colored := do
  let inputs := tx.inputs.map (·.prevout)
  let mut slots := ChangeSlots.new btcChange.isSome (w.changeUtxos inputs (some now))
    w.data.maxAllocationsPerUtxo maxUtxoAssetAllocations
  let sealAt (d : Option Outpoint) (k : Nat) : GraphSeal :=
    let blinding := now.toUInt64 * 13 + k.toUInt64
    match d with
    | none => GraphSeal.witnessVout (btcChange.getD 0).toUInt32 blinding
    | some o => GraphSeal.ofOutpoint o blinding
  let mut k := 0
  let mut out : Colored := {}
  let mut extraState : List (ContractId × List (Outpoint × Opout × AllocatedState)) := []
  for p in plans do
    let states := List.mergeSort
      (p.inputs.flatMap fun o => (w.stashState p.cid o).map fun (op, st) => (o, op, st))
      (fun a b => stateAmount a.2.2 ≤ stateAmount b.2.2)
    let mut mainB ← built (w.stock.transitionBuilder p.cid main.kind.typeName)
    let schema ← built (w.stock.contractSchema p.cid)
    let some mainDef := schema.transitions.find? mainB.transitionType
      | throw (.internal "main transition missing from the schema")
    let mainIns := mainDef.transitionSchema.inputs.keys
    let mainOuts := mainDef.transitionSchema.assignments.keys
    let mut added : AssignmentsCollection := {}
    let mut udaState : Option AllocatedState := none
    let mut mainInputs : List (Opout × AllocatedState) := []
    let mut sides : List (AssignmentType × SideTransfer) := []
    -- mint rights cannot be partly spent: only those the operation needs are inputs
    let inputsNeed := { p.needed with mint := p.need.mint }
    for (o, op, st) in states do
      if rejected.contains op || !added.contributes op.ty st inputsNeed then
        extraState := addExtraState extraState p.cid (o, op, st)
        continue
      added := added.addState op.ty st
      out := { out with spent := out.spent ++ [(p.assetId, o, assignmentOf op st)]
                        inputs := out.inputs ++ [(p.cid, op, st)] }
      udaState := some st
      if mainIns.contains op.ty then mainInputs := mainInputs ++ [(op, st)]
      else sides := updSide sides op.ty fun s => { s with inputs := s.inputs ++ [(op, st)] }
    if !added.enough p.need then throw (.insufficientAssignments p.assetId added)
    -- the recipients, then the change, each by the main transition when it assigns the type
    let mut mainUsed := false
    for lr in p.recipients do
      if let (.nonFungible, some (.data d)) := (lr.assignment, udaState) then
        mainUsed := true
        mainB ← built (mainB.addData "assetOwner" lr.builderSeal d.v)
        continue
      let paid : Option (AssignmentType × AllocatedState) := match lr.assignment with
        | .fungible n => if n == 0 then none else some (Schemas.osAsset, .amount n)
        | .inflationRight n => if n == 0 then none else some (Schemas.osInflation, .amount n)
        | .linkRight => some (Schemas.osLink, .void)
        | .mintRight => some (Schemas.osMint, .void)
        | _ => none
      if let some (ty, st) := paid then
        let (b, used, s') ← addOrSide mainB mainOuts sides ty lr.builderSeal st
        mainB := b
        mainUsed := mainUsed || used
        sides := s'
    let change := added.change p.need
    let changeOuts : List (AssignmentType × AllocatedState × Assignment) :=
      (if change.fungible > 0 then
        [(Schemas.osAsset, .amount change.fungible.toUInt64, .fungible change.fungible.toUInt64)]
       else []) ++
      (if change.inflation > 0 then
        [(Schemas.osInflation, .amount change.inflation.toUInt64,
          .inflationRight change.inflation.toUInt64)]
       else []) ++
      List.replicate change.mint (Schemas.osMint, .void, .mintRight)
    for (ty, st, a) in changeOuts do
      let (d, s') ← w.takeChangeSlot slots p.assetId a.mainAmount (ty == Schemas.osMint)
      slots := s'
      out := { out with changes := out.changes ++ [(p.assetId, a, d)] }
      let changeSeal := sealAt d k
      k := k + 1
      if !mainOuts.contains ty && mainIns.contains ty &&
          ((sides.lookup ty).bind (·.split)).isNone then
        let splitIns := mainInputs.filter (·.1.ty == ty)
        mainInputs := mainInputs.filter (·.1.ty != ty)
        let inAmount := (splitIns.map (stateAmount ·.2)).sum
        if inAmount < stateAmount st then throw (.internal "Unexpected error")
        let needed := inAmount - stateAmount st
        let splitSeal :=
          GraphSeal.ofOutpoint (inputs.headD default) (now.toUInt64 * 13 + k.toUInt64)
        k := k + 1
        sides := updSide sides ty fun s =>
          { s with inputs := s.inputs ++ splitIns, split := some (splitSeal, needed)
                   outputs := s.outputs ++ [(.revealed splitSeal, .amount needed.toUInt64)] }
      let (b, used, s') ← addOrSide mainB mainOuts sides ty (.revealed changeSeal) st
      mainB := b
      mainUsed := mainUsed || used
      sides := s'
    -- the transitions of the other types, by type, chunked by the inputs they take, each built
    -- from one builder of the type's default transition
    let mut ts : List Transition := []
    for (ty, side) in sides.mergeSort (fun a b => a.1.v ≤ b.1.v) do
      let some tt := schema.defaultTransitionFor? ty | throw (.internal "invalid schema")
      let some sideDef := schema.transitions.find? tt
        | throw (.internal "default transition missing from the schema")
      let maxIn := ((sideDef.transitionSchema.inputs.find? ty).map (·.maxValue)).getD Bound.u64
      let chunks := Nat.max 1 ((side.inputs.length + maxIn - 1) / maxIn)
      if side.outputs.length < chunks then
        throw (.internal s!"not enough outputs to move assignments of type {ty}")
      let builder ← built (w.stock.transitionBuilderRaw p.cid tt)
      let mut ins := side.inputs
      let mut outs := side.outputs
      for c in List.range chunks do
        let mut sb := builder
        for (op, st) in ins.take maxIn do
          sb ← built (sb.addInput op st)
        ins := ins.drop maxIn
        let n := if c + 1 == chunks then outs.length else 1
        for (s, st) in outs.take n do
          sb ← built (sb.addOwnedStateRaw ty s st)
        outs := outs.drop n
        let t ← built sb.completeTransition
        -- the main transition spends the split output, wherever completion sorted it
        if let some (s, needed) := side.split then
          let seals : List (BuilderSeal GraphSeal) := match t.assignments.find? ty with
            | some (.fungible l) => l.map (·.1)
            | _ => []
          if let some no := seals.findIdx? (·.revealed? == some s) then
            mainInputs := mainInputs ++ [(⟨t.id, ty, no.toUInt16⟩, .amount needed.toUInt64)]
        ts := ts ++ [t]
    for (op, st) in mainInputs do
      mainB ← built (mainB.addInput op st)
    -- the globals and metadata of the main transition
    match main with
    | .transfer => pure ()
    | .inflate =>
      mainUsed := true
      mainB ← built (mainB.addGlobalState "issuedSupply" (.amount p.need.inflation.toUInt64))
      mainB ← built (mainB.addMetadata "allowedInflation" (.amount change.inflation.toUInt64))
    | .burn _ reason =>
      mainUsed := true
      mainB ← built (mainB.addGlobalState "burnedAsset" (.amount p.need.fungible.toUInt64))
      if let some r := reason then
        mainB ← built (mainB.addGlobalState "burnReason" (.burnReason ⟨r⟩))
    | .link linkedTo =>
      mainUsed := true
      mainB ← built
        (mainB.addGlobalState "linkedToContract" (linkedContractValue linkedTo w.knownContracts))
    | .mint beforeBlock =>
      let paidTotal := (p.recipients.map (·.assignment.mainAmount)).sum
      mainB ← built (mainB.addGlobalState "issuedSupply" (.amount paidTotal.toUInt64))
      mainB ← built (mainB.addMetadata "beforeBlock" (.blockNumber ⟨beforeBlock.toUInt64⟩))
    -- left out when it spends nothing; one assigning or recording state must spend something
    if mainB.hasInputs then ts := ts ++ [← built mainB.completeTransition]
    else if mainUsed then
      throw (.internal "main transition assigning or recording state without inputs")
    out := { out with bundles := out.bundles ++ [(p.cid, ts)] }
  -- the states on the inputs that no asset's transitions move: those of an asset on inputs
  -- selected for another one, those of the other contracts
  for g in w.stock.geneses do
    let own := (plans.find? (·.cid == g.contractId)).map (·.inputs)
    for o in inputs do
      if own.any (·.contains o) then continue
      for (op, st) in w.stashState g.contractId o do
        extraState := addExtraState extraState g.contractId (o, op, st)
  -- each moves to change by a transition of its own, of its type's default transition
  for (cid, states) in extraState do
    let schema ← built (w.stock.contractSchema cid)
    let mut ts : List Transition := []
    for (o, op, st) in states do
      let some tt := schema.defaultTransitionFor? op.ty | throw (.internal "invalid schema")
      let builder ← built (w.stock.transitionBuilderRaw cid tt)
      let a := assignmentOf op st
      let (d, s') ← w.takeChangeSlot slots (toString cid) a.mainAmount (op.ty == Schemas.osMint)
      slots := s'
      let eb ← built (builder.addInput op st)
      let eb ← built (eb.addOwnedStateRaw op.ty (.revealed (sealAt d k)) st)
      ts := ts ++ [← built eb.completeTransition]
      k := k + 1
      out := { out with extra := out.extra ++ [(toString cid, o, a, d)] }
    let bundles := if out.bundles.any (·.1 == cid) then
        out.bundles.map fun (c, xs) => if c == cid then (c, xs ++ ts) else (c, xs)
      else out.bundles ++ [(cid, ts)]
    out := { out with bundles }
  return out

/-- Rows of an outgoing operation (`save_transfers`): the batch with the operation key, its
inputs reserved while it waits (its callers check them with `Db.checkReservable`), and the
bitcoin change output, registered even with no RGB
change on it. Per asset of the operation a user-driven transfer of its kind with the allocations
its transitions spend, its change, a row for what a burn or a link asks for, and per recipient a
transfer with its proxy data, its recipient proxy endpoints and, for a proxy recipient, the
sender proxy endpoint; an inflation output is issued to a new output of the wallet. Per asset
moved along a transfer that is not user-driven. `hashes` are the consignment hashes by asset
once the consignments exist. -/
def saveTransfers (w : Wallet) (op : PendingOp) (status : TransferStatus)
    (hashes : List (String × String) := []) : Wallet := Id.run do
  let tx := op.tx
  let (bi, db) := w.db.freshBatch
  let batch : DbBatchTransfer :=
    { idx := bi, txid := some tx.txid, status, createdAt := op.createdAt
      updatedAt := op.createdAt, expiration := op.expiration
      minConfirmations := op.minConfirmations, incoming := false
      operationSecretKey := op.operationSecretKey }
  let senderPk := op.operationSecretKey.map fun s => (⟨s⟩ : ProxyCrypto.SecretKey).pk
  let senderUrl := op.senderTransportEndpoint.bind fun e =>
    (TransportEndpoint.new e).toOption.map (·.endpoint)
  let mut db := db.addBatch batch
  if status == .initiated || status == .waitingCounterparty then
    db := { db with reserved := db.reserved ++ tx.inputs.map fun i => ⟨i.prevout, none, some bi⟩ }
  if let some (v, sats) := op.btcChange then
    db := (db.setTxo (tx.outpoint v) sats (exists_ := false)).2
  let destOf (d : Option Outpoint) : Option Outpoint :=
    d <|> op.btcChange.map fun (v, _) => tx.outpoint v
  let color (db : Db) (o : Option Outpoint) (ati : Nat) (ty : ColoringType) (a : Assignment) : Db :=
    match o.bind db.txo? with
    | some t =>
      let (ci, d) := db.fresh
      { d with colorings := d.colorings ++ [⟨ci, t.idx, ati, ty, a⟩] }
    | none => db
  for (assetId, lrs) in op.recipients do
    let (ati, d) := db.fresh
    let at_ : DbAssetTransfer := ⟨ati, true, bi, some assetId, some op.kind⟩
    db := { d with assetTransfers := d.assetTransfers ++ [at_] }
    for (_, o, a) in op.spent.filter (·.1 == assetId) do
      db := color db (some o) ati .input a
    for (_, a, dst) in op.changes.filter (·.1 == assetId) do
      db := color db (destOf dst) ati .change a
    let requested : Option Assignment := match op.main with
      | .burn amount _ => some (.fungible amount.toUInt64)
      | .link _ => some .linkRight
      | _ => none
    if let some ra := requested then
      let (ti, d) := db.fresh
      db := { d with transfers := d.transfers ++
        [{ idx := ti, assetTransferIdx := ati, requestedAssignment := some ra
           consignmentHash := hashes.lookup assetId }] }
    for lr in lrs do
      if op.main == .inflate then
        let v := lr.vout.getD 0
        let (txoIdx, d) := match db.txo? (tx.outpoint v) with
          | some t => (t.idx, db)
          | none => db.setTxo (tx.outpoint v) lr.amountSat (exists_ := false)
        let (ci, d) := d.fresh
        let (ti, d) := d.fresh
        db := { d with
          colorings := d.colorings ++ [⟨ci, txoIdx, ati, .issue, lr.assignment⟩]
          transfers := d.transfers ++
            [{ idx := ti, assetTransferIdx := ati, requestedAssignment := some lr.assignment
               recipientId := some lr.recipientId
               recipientType := some (.witness (some v.toUInt32))
               consignmentHash := hashes.lookup assetId, recipientEncryption := lr.encryption }] }
        continue
      let (ti, d) := db.fresh
      let proxyTransferId := match senderPk, lr.publicKey with
        | some spk, some _ => some (lr.proxyIds spk).2
        | _, _ => none
      let tr : DbTransfer :=
        { idx := ti, assetTransferIdx := ati, requestedAssignment := some lr.assignment
          recipientId := some lr.recipientId, recipientPubkey := lr.publicKey
          consignmentHash := hashes.lookup assetId, recipientEncryption := lr.encryption
          proxyTransferId, invoiceExpiration := lr.invoiceExpiration }
      db := { d with
        transfers := d.transfers ++ [tr]
        endpoints := d.endpoints ++
          lr.endpoints.map fun e => ⟨ti, e.endpoint, .recipientProxy, e.used⟩ }
      if !lr.endpoints.isEmpty then
        if let some url := senderUrl then db := db.saveSenderProxy ti url
  -- the allocations moved along: an input and a change coloring each
  for assetId in (op.extra.map (·.1)).eraseDups do
    let (ati, d) := db.fresh
    let at_ : DbAssetTransfer := ⟨ati, false, bi, some assetId, some .transfer⟩
    db := { d with assetTransfers := d.assetTransfers ++ [at_] }
    for (_, o, a, dst) in op.extra.filter (·.1 == assetId) do
      db := color db (some o) ati .input a
      db := color db (destOf dst) ati .change a
  return { w with db }

/-- `update_or_save_transfers`: the batch a non-dry-run begin saved gets its new status, the
consignment hashes its transfers miss and, with `syncUsed`, the `used` flags of the recipient
proxy endpoints the consignments were posted to; after a dry-run begin the rows are saved now. -/
def updateOrSaveTransfers (w : Wallet) (op : PendingOp) (status : TransferStatus)
    (hashes : List (String × String)) (now : Nat) (syncUsed : Bool := true) : Wallet :=
  match w.db.batchByTxid? op.txid false with
  | none => w.saveTransfers op status hashes
  | some b =>
    let db := w.db.setBatchStatus b.idx status now
    let backfill (db : Db) (a : DbAssetTransfer) : Db :=
      match a.assetId.bind fun id => hashes.lookup id with
      | none => db
      | some h => (db.transfersOf a.idx).foldl (fun db t =>
          if t.consignmentHash.isSome then db
          else db.updateTransfer t.idx fun t => { t with consignmentHash := some h }) db
    let db := (db.assetTransfersOf b.idx).foldl backfill db
    let locals := op.recipients.flatMap (·.2)
    let setUsed (db : Db) (t : DbTransfer) : Db :=
      match locals.find? (some ·.recipientId == t.recipientId) with
      | none => db
      | some lr => (db.recipientProxiesOf t.idx).foldl (fun db e =>
          db.setEndpointUsed t.idx e.endpoint
            ((lr.endpoints.find? (·.endpoint == e.endpoint)).any (·.used))) db
    { w with db := if syncUsed then (db.transfersOfBatch b.idx).foldl setUsed db else db }

/-- Build the witness transaction of an RGB operation (`try_prepare_psbt`): when the selected
inputs cannot pay outputs and fee, add the largest spendable UTXO holding no allocation (one not
reserved by another operation), one at a time; with none left the operation fails with
`insufficientAllocationSlots`. -/
def buildColoredTx (w : Wallet) (selected : List DbTxo) (outs : List TxOut) (change : Script)
    (feeRate : Nat) (now : Option Nat := none) : Result (Tx × List DbTxo) := Id.run do
  let mut selected := selected
  let free := ((w.inputUnspents now).filter fun (t, allocs) =>
    !(selected.any (·.outpoint == t.outpoint)) &&
      (allocs.filter (·.status != .failed)).isEmpty).map (·.1)
  -- the largest last, as rgb-lib pops it from the UTXOs sorted by amount
  let mut extra := (free.mergeSort fun a b => a.btcAmount ≤ b.btcAmount).reverse
  for _ in List.range (extra.length + 1) do
    match buildTx (selected.map fun t => (t.outpoint, t.btcAmount)) outs change feeRate with
    | .ok tx => return .ok (tx, selected)
    | .error (.insufficientBitcoins _ _) =>
      match extra with
      | [] => return .error .insufficientAllocationSlots
      | t :: rest => selected := selected ++ [t]; extra := rest
    | .error e => return .error e
  return .error .insufficientAllocationSlots

/-! ## Reject lists of the spent assets -/

/-- The reject list published at `src` (`reject_list`), read as the standalone validation reads
it, the chains of the wallet's EVM endpoints checked going online; `known` names operations. -/
def rejectList (w : Wallet) (world : World) (known : List OpId) (src : RejectListSource) :
    Result RejectList := do
  let r := NoWallet.remoteRejectListResolver world.rejectListWeb world.evmNet w.evmRpcUrls true
  return (← NoWallet.resolveRejectList r known src).1

/-- Reject lists read during one operation, by source. -/
abbrev RejectLists := List (RejectListSource × RejectList)

/-- The reject list check of a colored operation (`prepare_rgb_psbt`), per asset in plan order:
an asset with a reject list composes the transfer of the `fascia` with its operations DAG
(`transfer_from_fascia_with_dag`, no SPV proofs), reads the list unless `lists` holds it, and
checks the inputs its transitions spend. Returns the first asset with rejected inputs, with their
states, and the lists read. -/
def rejectedInputs (w : Wallet) (world : World) (main : MainTransition) (fascia : Fascia)
    (plans : List AssetPlan) (colored : Colored) (lists : RejectLists) :
    Result (Option (String × List (Opout × AllocatedState)) × RejectLists) := do
  let mut lists := lists
  let tx := fascia.sealWitness.tx
  for p in plans do
    let a ← w.asset? p.assetId
    let some g := w.stock.genesis? p.cid | throw (.assetNotFound p.assetId)
    let source ← (NoWallet.genesisRejectListSource a.schema g).mapError fun e =>
      .internal s!"invalid reject list in a validated genesis: {e}"
    let some src := source | continue
    let outs := p.recipients.filterMap fun lr => match lr.beneficiary, lr.vout with
      | .witnessVout _, some v => some (tx.outpoint v)
      | _, _ => none
    let secrets := p.recipients.filterMap fun lr => match lr.beneficiary with
      | .blindedSeal s => some s
      | _ => none
    -- `requested_opids`: the burn or link transitions of the asset's bundle
    let requested := match main with
      | .burn .. | .link _ => ((fascia.bundles.find? p.cid).map fun b =>
          (b.knownTransitions.filter (·.transition.transitionType == main.kind.transitionType)).map
            (·.opid)).getD []
      | _ => []
    let (_, opsDag, _) ← (w.stock.transferFromFasciaWithDag p.cid outs secrets requested
      fascia).mapError stockError
    let dag : List Rgb.Lib.DagNode := opsDag.map fun n => ⟨n.opid, n.spent⟩
    -- read once per operation, so that its retries decide on the same list
    let list ← match lists.lookup src with
      | some l => pure l
      | none => w.rejectList world (dag.map (·.opid) ++ w.stock.opBundle.map (·.1)) src
    if (lists.lookup src).isNone then lists := lists ++ [(src, list)]
    let inputs := (colored.inputs.filter (·.1 == p.cid)).map (·.2)
    let rejected ← NoWallet.rejectedOrigins dag list (inputs.map (·.1))
    if !rejected.isEmpty then
      return (some (p.assetId, inputs.filter (rejected.contains ·.1)), lists)
  return (none, lists)

/-- Retries of an operation's input selection: each one leaves out an input never left out
before, so the wallet's allocations bound them. -/
def rejectRetries (w : Wallet) : Nat := w.stock.allocs.length + 1

/-- Prepare a send (`send_begin_impl`): checks, selection, transaction and coloring; the rows
are saved unless a dry run. `recipientMap` maps asset ids to their recipients. The proxies it asks
(`server.info`, `invoice.check`) do not change; a multisig wallet's change addresses come from its
hub, one per transaction tried. -/
def sendBeginImpl (w : Wallet) (recipientMap : List (String × List Recipient))
    (donation : Bool) (feeRate : Nat) (minConfirmations : Nat) (expiration : Nat)
    (senderEndpoint : Option String := none) (dryRun : Bool := false) :
    Net (Wallet × PendingOp) := do
  let world ← get
  let now := world.now
  if recipientMap.isEmpty || recipientMap.any (·.2.isEmpty) then throw .invalidRecipientMap
  checkOperationExpiration now expiration
  if let some e := senderEndpoint then discard (TransportEndpoint.new e)
  let (opKey, w) := w.newOperationKey now
  checkFeeRate feeRate
  let mut locals : List (String × List LocalRecipient) := []
  let mut vout := 1
  let mut i := 0
  for (assetId, rs) in recipientMap do
    let a ← w.asset? assetId
    w.checkSchemaSupport a.schema
    let mut ls : List LocalRecipient := []
    for r in rs do
      if !r.transportEndpoints.isEmpty && senderEndpoint.isNone then
        throw (.invalidTransportEndpoint "missing sender transport endpoint")
      let lr ← w.parseRecipient now a.schema r vout i opKey
      if lr.vout.isSome then vout := vout + 1
      i := i + 1
      if lr.assignment == .linkRight && ls.any (·.assignment == .linkRight) then
        throw (.invalidRecipientData "the link right can only be sent to a single recipient")
      ls := ls ++ [lr]
    locals := locals ++ [(assetId, ls)]
  let invoiceExps : List Nat := (locals.flatMap (·.2)).filterMap (·.invoiceExpiration)
  if !donation then
    if let some m := invoiceExps.min? then
      if expiration + invoiceExpirationMarginSecs > m then throw .invalidExpiration
  let usable := usableEndpoints world (locals.flatMap (·.2))
  locals := locals.map fun (a, ls) => (a, ls.map (·.markUsable usable))
  checkUsableEndpoints (locals.flatMap (·.2))
  let ids := (locals.flatMap (·.2)).map (·.recipientId)
  if ids.eraseDups.length != ids.length then throw .recipientIdDuplicated
  let cands := w.inputUnspents (some now)
  let sortedAssets := locals.mergeSort fun a b => a.1 ≤ b.1
  -- what each asset needs, increased by the state of its inputs found rejected
  let mut needed : List (String × AssignmentsCollection) := []
  let mut rejected : List Opout := []
  let mut lists : RejectLists := []
  let mut prepared : Option (List AssetPlan × Colored × Fascia × Option Nat) := none
  let mut w := w
  for attempt in List.range w.rejectRetries do
    -- input selection, per asset in ascending id order, from the same candidates: a UTXO
    -- selected for an asset counts for the next ones too
    let mut sel : SelectedInputs := {}
    let mut plans : List AssetPlan := []
    let mut selected : List DbTxo := []
    for (assetId, ls) in sortedAssets do
      let need0 := AssignmentsCollection.ofList (ls.map (·.assignment))
      let need := { need0 with mint := min need0.mint 1 }
      let more := (needed.lookup assetId).getD need
      let (spend, sel') ← selectInputs assetId more cands sel (maxInputAllocations .transfer)
      sel := sel'
      let some cid := w.contractIdOf? assetId | throw (.assetNotFound assetId)
      plans := plans ++ [{ assetId, cid, recipients := ls, inputs := spend.inputs.map (·.outpoint)
                           need, needed := more }]
      selected := selected ++
        spend.inputs.filter fun t => !(selected.any (·.outpoint == t.outpoint))
    -- each proxy recipient's invoice must take a transfer on one of its usable proxies
    if attempt == 0 then
      for lr in locals.flatMap (·.2) do
        if lr.endpoints.isEmpty then continue
        let servers :=
          (lr.endpoints.filter (·.usable)).filterMap fun e => world.proxies.lookup e.endpoint
        Proxy.checkInvoiceAvailable servers (lr.proxyIds "").1
    -- bitcoin side: OP_RETURN, witness outputs, colored change; add empty UTXOs to pay the fee
    let witnessOuts := (locals.flatMap (·.2)).filterMap fun lr => match lr.beneficiary with
      | .witnessVout s => some (⟨lr.amountSat.toUInt64, s⟩ : TxOut)
      | _ => none
    let (changeScript, w') ← w.coloredOutputAddressN
    w := w'
    let (tx0, _) ←
      w.buildColoredTx selected (⟨0, .opReturn none⟩ :: witnessOuts) changeScript feeRate
        (some now)
    let changeVout? : Option Nat :=
      if tx0.outputs.length > 1 + witnessOuts.length then some (1 + witnessOuts.length) else none
    let colored ← w.colorOperation now tx0 changeVout? .transfer plans rejected
    Net.ofResult (pushedTransitionsFit colored.bundles)
    let committed := colored.bundles.map fun (c, ts) => (c, TransitionBundle.ofTransitions ts)
    let fascia ← Net.ofResult ((commitBundles tx0 committed now.toUInt64).mapError fun e =>
      .internal s!"Error creating RGB commitment: {e.message}")
    -- the stripped PSBT must parse back before anything is saved (`check_psbt_parsable`)
    Net.ofResult (checkPsbtParsable (w.psbtOf fascia.sealWitness.tx) false)
    let (found, lists') ← w.rejectedInputs world .transfer fascia plans colored lists
    lists := lists'
    match found with
    | none =>
      prepared := some (plans, colored, fascia, changeVout?)
      break
    | some (assetId, rs) =>
      let base := ((needed.lookup assetId).orElse fun _ =>
        (plans.find? (·.assetId == assetId)).map (·.need)).getD {}
      let more := rs.foldl (fun c (o, st) => c.addState o.ty st) base
      needed := (needed.filter (·.1 != assetId)) ++ [(assetId, more)]
      rejected := rejected ++ rs.map (·.1)
  let some (_, colored, fascia, changeVout?) := prepared
    | throw (.internal "reject list retries exhausted")
  let tx := fascia.sealWitness.tx
  -- the txid naming the operation is that of the extracted PSBT (`prepare_transfer_psbt`)
  discard <| extractSigned (w.psbtOf tx)
  let btcChange := changeVout?.map fun v =>
    (v, ((tx.outputAt? v.toUInt32).map (·.value.toNat)).getD 0)
  let op : PendingOp := { txid := tx.txid, tx, fascia := some fascia, main := .transfer, donation
                          minConfirmations, expiration := some expiration
                          recipients := sortedAssets, senderTransportEndpoint := senderEndpoint
                          operationSecretKey := some opKey.seed, createdAt := now
                          spent := colored.spent, changes := colored.changes, extra := colored.extra
                          btcChange }
  -- database rows; the inputs reserved (`reserve_colored_txos`), the colored UTXOs a vanilla
  -- operation reserved being selectable
  w := { w with pending := (w.pending.filter (·.txid != tx.txid)) ++ [op] }
  if !dryRun then
    w.db.checkReservable tx
    w := saveTransfers w op .initiated
  return (w, op)

/-- The batch transfer a begin saved: none after a dry run. -/
def savedBatch? (w : Wallet) (op : PendingOp) (dryRun : Bool) : Option Nat :=
  if dryRun then none else (w.db.batchByTxid? op.txid false).map (·.idx)

/-- `send_begin`: online, then `sendBeginImpl`; a backup becomes required unless a dry run. The
result names the PSBT, the batch transfer and the fascia file with the MPC entropy. -/
def sendBegin (w : Wallet) (world : World) (o : Online)
    (recipientMap : List (String × List Recipient)) (donation : Bool) (feeRate : Nat)
    (minConfirmations : Nat) (expiration : Nat) (senderEndpoint : Option String := none)
    (dryRun : Bool := false) : Result (Wallet × SendBeginResult) := do
  w.checkOnline o
  let (w, op) ← ((w.sendBeginImpl recipientMap donation feeRate minConfirmations expiration
    senderEndpoint dryRun).exec world).1
  let w := if dryRun then w else w.updateBackupInfo world.now
  return (w, { psbt := w.psbtOf op.tx, batchTransferIdx := w.savedBatch? op dryRun
               details := { fasciaPath := w.fasciaPath op.txid, minConfirmations
                            entropy := op.entropy, isDonation := donation } })

/-- Broadcast the signed transaction of batch `bi`, apply it (`afterBroadcast`), consume the
fascia (`broadcast_and_update_rgb`) and wait for confirmations. -/
def broadcastSigned (w : Wallet) (bi : Nat) (tx : Tx) (fascia : Option Fascia) : Net Wallet := do
  broadcastTx w tx
  let stock ← match fascia with
    | some f =>
      Net.ofResult ((w.stock.consumeFascia f .tentative).mapError fun e => .internal (reprStr e))
    | none => pure w.stock
  let now ← Net.now
  let w := w.afterBroadcast tx now
  let db := w.db.setBatchStatus bi .waitingConfirmations now
  return { w with db, stock }

/-- Broadcast an ended send (`broadcast_batch`): the signed transaction its end wrote and the
fascia of its begin. -/
def broadcastOp (w : Wallet) (bi : Nat) : Net Wallet := do
  let some b := w.db.batch? bi | throw (.batchTransferNotFound bi)
  let some t := b.txid | throw (.internal "missing txid")
  let some op := w.pending.find? (·.txid == t) | throw (.unknownTransfer (toString t))
  -- without `signed.tx`, the legacy `signed.psbt` is read
  let some tx := op.signedTx | throw (.io Backup.notFound)
  w.broadcastSigned bi tx op.fascia

/-- `broadcast_batch` as a call of its own. -/
def broadcastBatch (w : Wallet) (world : World) (bi : Nat) : Result (Wallet × World) :=
  let (r, world) := (w.broadcastOp bi).exec world
  r.map (·, world)

/-- Errors of `consignment.post` after which another endpoint of the recipient is tried, the
last one being reported when none takes the transfer. -/
def postRefusals : List Error :=
  [.invoiceNotReserved, .invoiceExpired, .invoiceQuotaExceeded, .transferIdDeleted, .proxyDraining]

/-- `post_transfer_data`: post an asset's consignment, then its media, for each proxy recipient,
encrypted for it unless it does not support encryption, to the first usable endpoint that takes
them, with the proof of work the proxy asks for. Each usable endpoint's client is built first;
then, with media, an endpoint whose proxy does not tell its `max_media` (`server.info`) is
skipped, and one accepting fewer media than the digests posted is refused (`proxyTooManyMedia`).
A recipient no endpoint takes fails the send; a client that cannot be built, a proxy that does
not answer, a media file missing from the media directory or a media the proxy refuses aborts
it. -/
def postTransferData (recipients : List LocalRecipient) (c : Consignment) (medias : List Media)
    (sender : ProxyCrypto.SecretKey) (senderEndpoint : Option String) (consignmentHash : String)
    (batch : Bool) : Net (List LocalRecipient) := do
  let now ← Net.now
  let mediaCount := (medias.map (·.digest)).eraseDups.length
  let mut out : List LocalRecipient := []
  for lr in recipients do
    if lr.endpoints.isEmpty then
      out := out ++ [lr]
      continue
    let some se := senderEndpoint | throw (.internal "missing sender transport endpoint")
    let keys := ProxyCrypto.deriveShared sender (lr.publicKey.getD "")
    let file := ProxyCrypto.Blob.forRecipient lr.encryption keys.symKey (.consignment c)
    let post := Proxy.ConsignmentPost.make sender (lr.proxyIds sender.pk).1 se consignmentHash batch
      file now
    -- each media encrypted with its digest as the plaintext hash (`encrypt_to_tempfile`)
    let mediaPost (m : Media) : Net Proxy.MediaPost := do
      let bytes ← Net.ofFs (readFile m.filePath)
      let blob : ProxyCrypto.Blob := if lr.encryption == .unsupported then .plain (.bytes bytes)
        else ProxyCrypto.Blob.encrypt (.bytes bytes) keys.symKey m.digest
      return Proxy.MediaPost.make sender post.transferId (keys.mediaId m.digest) blob
    let mut eps := lr.endpoints
    let mut refusal : Option Error := none
    let mut found := false
    for (e, j) in lr.endpoints.zipIdx do
      if !e.usable then continue
      ProxyClient.buildClient
      if mediaCount > 0 then
        let maxMedia := ((← get).proxies.lookup e.endpoint).bind fun s =>
          s.serverInfo.result.bind Proxy.proxyMaxMedia
        let some maxMedia := maxMedia | continue
        if mediaCount > maxMedia then
          refusal := some .proxyTooManyMedia
          continue
      let s ← ProxyClient.proxyAt e.endpoint
      match s.postConsignmentWithPow post now with
      | .ok s' =>
        ProxyClient.storeProxy e.endpoint s'
        for m in medias do
          let mp ← mediaPost m
          ProxyClient.storeProxy e.endpoint
            (← Net.ofResult ((← ProxyClient.proxyAt e.endpoint).mediaPost mp))
        eps := eps.set j { e with used := true }
        found := true
        break
      | .error err =>
        if postRefusals.contains err then refusal := some err
        else if err matches .proxyCannotChange _ then throw err
    if !found then throw (refusal.getD .noValidTransportEndpoint)
    out := out ++ [{ lr with endpoints := eps }]
  return out

/-- `ack.prepare` on the sender proxy (`send_end`): the operation with the signed transaction
`signed` encrypted for each proxy recipient. A cleared signed transaction is not an error; an
expiration the proxy refuses is, unless the proxy knows the operation already (then nothing is
posted). Gives the broadcast deadline and whether the operation expired. -/
def prepareAck (w : Wallet) (op : PendingOp) (signed : Tx) (sender : ProxyCrypto.SecretKey)
    (hashes : List (String × String)) : Net (Option Nat × Bool) := do
  let proxyRecipients := op.recipients.flatMap fun (a, ls) =>
    (ls.filter (!·.endpoints.isEmpty)).map (a, ·)
  if op.donation || proxyRecipients.isEmpty then return (none, false)
  let txHash := (ProxyCrypto.Payload.tx signed).hash
  let transferData := proxyRecipients.map fun (a, lr) =>
    ((lr.proxyIds sender.pk).2,
      Proxy.AckTransferData.make sender (lr.publicKey.getD "") ((hashes.lookup a).getD "") signed)
  let some expiration := op.expiration | throw (.internal "missing expiration")
  let some se := op.senderTransportEndpoint
    | throw (.internal "missing sender transport endpoint")
  let url := (← Net.ofResult (TransportEndpoint.new se)).endpoint
  let grace ← ProxyClient.senderRetentionGrace url
  let s ← ProxyClient.proxyAt url
  let message := Proxy.Msg.prepareAckAuth sender.pk (toString expiration) txHash transferData
  let prep : Proxy.AckPrepare :=
    { transferData, expiresAt := expiration, signedTxHash := txHash, senderPk := sender.pk
      signature := ProxyClient.authSignature w.proxyAuthKeys url message }
  match s.ackPrepare prep with
  | .ok s' =>
    ProxyClient.storeProxy url s'
    return (some (expiration + grace), false)
  | .error .signedTxCleared => return (some (expiration + grace), false)
  | .error .expirationInvalid =>
    let r ← ProxyClient.getAck url (transferData.map (·.1)) sender
    if !(← Net.ofResult (Proxy.senderProxyKnowsOperation (Proxy.errorOf? r))) then
      throw .expirationInvalid
    return (some (expiration + grace), true)
  | .error e => throw e

/-- `send_end_impl` as a step on the signed PSBT: a send that progressed cannot end again; the
signed transaction extracted (`get_transfer_end_data`); consignments, embedding it for a
donation; `signed.tx`; `ack.prepare` and the posts for proxy recipients; then a donation is
broadcast and waits for confirmations while a transfer waits for the ACKs. -/
def sendEndStep (w : Wallet) (p : Psbt) : Net (Wallet × OperationResult) := do
  let txid := p.tx.txid
  if let some b := w.db.batchByTxid? txid false then
    if b.status != .initiated && b.status != .waitingCounterparty then
      throw (.cannotEndTransfer (toString txid))
  let signed ← Net.ofResult (extractSigned p)
  let some op := w.pending.find? (·.txid == txid) | throw (.unknownTransfer (toString txid))
  if op.kind != .transfer then throw (.wrongOperation (toString txid))
  let some fascia := op.fascia | throw (.internal "missing fascia")
  let fascia := if op.donation then fascia.updateWitnessTx signed else fascia
  -- one consignment per asset with recipients, with the SPV proofs the indexer gives, which the
  -- stash keeps (`gen_consignments`)
  let spv := w.spvResolver (← get)
  let mut stock := w.stock
  let mut cons : List (String × Consignment) := []
  for (assetId, ls) in op.recipients do
    let some cid := w.contractIdOf? assetId | continue
    let secrets := ls.filterMap fun lr => match lr.beneficiary with
      | .blindedSeal s => some s
      | _ => none
    let outs := ls.filterMap fun lr => match lr.beneficiary, lr.vout with
      | .witnessVout _, some v => some (op.tx.outpoint v)
      | _, _ => none
    let (c, proofs) ← Net.ofResult ((stock.transferFromFascia cid outs secrets [] fascia
      (some spv)).mapError stockError)
    stock := stock.storeSpvProofs proofs
    cons := cons ++ [(assetId, c)]
  -- the files stay when a later step fails
  w.modifyFiles (·.writeSent txid cons)
  let w := { w with stock }
  let some seed := op.operationSecretKey | throw (.internal "missing operation secret key")
  let sender : ProxyCrypto.SecretKey := ⟨seed⟩
  let batch := (op.recipients.map (·.2.length)).sum > 1
  let hashes := cons.map fun (a, c) => (a, (ProxyCrypto.Payload.consignment c).hash)
  let (deadline, expired) ← w.prepareAck op signed sender hashes
  let mut recipients := op.recipients
  if !expired then
    recipients ← op.recipients.mapM fun (a, ls) => do
      let some c := cons.lookup a | return (a, ls)
      let medias := ((w.db.asset? a).map fun x =>
        w.assetMedias x (if x.schema == .uda then w.getAssetToken x.idx else none)).getD []
      return (a, ← postTransferData ls c medias sender op.senderTransportEndpoint
        ((hashes.lookup a).getD "") batch)
  let op : PendingOp := { op with recipients, signedTx := some signed }
  let now ← Net.now
  let w : Wallet :=
    { w with pending := w.pending.map fun (p : PendingOp) => if p.txid == txid then op else p }
  if op.donation then
    let w := w.updateOrSaveTransfers op .waitingConfirmations hashes now
    let bi := ((w.db.batchByTxid? txid false).map (·.idx)).getD 0
    return (← w.broadcastSigned bi signed (some fascia), ⟨txid, bi, op.entropy⟩)
  -- after a dry-run begin, saving reserves the inputs
  if (w.db.batchByTxid? txid false).isNone then Net.ofResult (w.db.checkReservable op.tx)
  let w := w.updateOrSaveTransfers op .waitingCounterparty hashes now
  let bi := ((w.db.batchByTxid? txid false).map (·.idx)).getD 0
  let db := match deadline with
    | some d => w.db.updateBatch bi fun b => { b with broadcastDeadline := some d }
    | none => w.db
  return ({ w with db }, ⟨txid, bi, op.entropy⟩)

/-- End a send with its signed PSBT (`send_end`): online, the PSBT read, then `sendEndStep`, whose
world keeps the consignments it writes in the operation's directory when a later step fails. -/
def sendEnd (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt) :
    Result (Wallet × World × OperationResult) := do
  w.checkOnline o
  let p ← readPsbt psbt
  let (r, world) := (w.sendEndStep p).exec world
  let (w, res) ← r
  return (w.updateBackupInfo world.now, world, res)

/-- `send`: a wallet that can sign, online; a dry-run begin, signed, then the end. -/
def send (w : Wallet) (world : World) (o : Online) (recipientMap : List (String × List Recipient))
    (donation : Bool) (feeRate : Nat) (minConfirmations : Nat) (expiration : Nat)
    (senderEndpoint : Option String := none) : Result (Wallet × World × OperationResult) := do
  if w.keys.watchOnly then throw .watchOnly
  w.checkOnline o
  let (w, op) ← ((w.sendBeginImpl recipientMap donation feeRate minConfirmations expiration
    senderEndpoint (dryRun := true)).exec world).1
  let p ← w.signAll (w.psbtOf op.tx)
  let (r, world') := (w.sendEndStep p).exec world
  let (w, res) ← r
  return (w.updateBackupInfo world.now, world', res)

end Wallet

end Rgb.Lib
