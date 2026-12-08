import Rgb.Lib.Enums
import Rgb.Lib.Constants
import Rgb.Stl.Types
import Rgb.Bitcoin.Psbt

/-!
# rgb-lib public objects

The data the wallet API takes and returns.
-/

namespace Rgb.Lib

/-- Wallet setup (`WalletData`). -/
structure WalletData where
  dataDir : String := "/data"
  bitcoinNetwork : BitcoinNetwork
  databaseType : DatabaseType := .sqlite
  /-- At most this many allocations per UTXO; must be positive. The cap used is
  `min maxAllocationsPerUtxo 65535`. -/
  maxAllocationsPerUtxo : Nat
  /-- Schemas the wallet issues, sends and receives; must not be empty. -/
  supportedSchemas : List AssetSchema
  /-- Allow IFA and BFA on mainnet. -/
  allowRecklessSchemas : Bool := false
  /-- Always hand out vanilla address #0. -/
  addressReuseVanilla : Bool := false
  /-- Send wallet-picked colored outputs to colored address #0. -/
  addressReuseColoredAuto : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Effective allocation cap of a UTXO. -/
def WalletData.allocationCap (w : WalletData) : Nat := min w.maxAllocationsPerUtxo maxUtxoAssetAllocations

/-- Singlesig keys (`SinglesigKeys`); no mnemonic means watch-only. -/
structure SinglesigKeys where
  accountXpubVanilla : String
  accountXpubColored : String
  vanillaKeychain : Nat := keychainBtc
  masterFingerprint : String
  mnemonic : Option String := none
  witnessVersion : WitnessVersion := .taproot
  deriving DecidableEq, Repr, Inhabited

def SinglesigKeys.watchOnly (k : SinglesigKeys) : Bool := k.mnemonic.isNone

/-- Colored and vanilla descriptors of a wallet (`WalletDescriptors`). -/
structure WalletDescriptors where
  colored : String
  vanilla : String
  deriving DecidableEq, Repr, Inhabited

/-- Asset balance (`Balance`): amounts above `u64::MAX` are capped. -/
structure Balance where
  settled : Nat := 0
  future : Nat := 0
  spendable : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Bitcoin balance per keychain, in sats. -/
structure BtcBalance where
  vanilla : Balance
  colored : Balance
  deriving DecidableEq, Repr, Inhabited

/-- Media file, named by the hex SHA-256 of its content. -/
structure Media where
  filePath : String
  digest : String
  mime : String
  deriving DecidableEq, Repr, Inhabited

/-- `Media::from_attachment`: the hex digest, the media type as text, the file `dir/<digest>`. -/
def Media.ofAttachment (dir : String) (a : Attachment) : Media :=
  let digest := Hex.ofBytes a.digest
  ⟨dir ++ "/" ++ digest, digest, a.ty.text⟩

/-- Media a token embeds, as rgb-lib shows it (`EmbeddedMedia`): its media type as text. -/
structure EmbeddedMedia where
  mime : String
  data : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- A UDA token (`Token`); attachments by id, in id order (rgb-lib's `HashMap<u8, Media>`). -/
structure Token where
  index : Nat
  ticker : Option String := none
  name : Option String := none
  details : Option String := none
  embeddedMedia : Option Lib.EmbeddedMedia := none
  media : Option Media := none
  attachments : List (Nat × Media) := []
  reserves : Option ProofOfReserves := none
  deriving DecidableEq, Repr, Inhabited

/-- A token as an asset listing shows it (`TokenLight`): whether it embeds media and proves
reserves. -/
structure TokenLight where
  index : Nat
  ticker : Option String := none
  name : Option String := none
  details : Option String := none
  embeddedMedia : Bool := false
  media : Option Media := none
  attachments : List (Nat × Media) := []
  reserves : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `Token::from_token_data`: media and attachments as files of the media directory `dir`. -/
def Token.ofTokenData (dir : String) (t : TokenData) : Token :=
  { index := t.index.v.toNat, ticker := t.ticker.map (·.s), name := t.name.map (·.s)
    details := t.details.map (·.s)
    embeddedMedia := t.preview.map fun p => ⟨p.ty.text, p.data⟩
    media := t.media.map (Media.ofAttachment dir)
    attachments := t.attachments.map fun (k, a) => (k.toNat, Media.ofAttachment dir a)
    reserves := t.reserves }

/-- `From<Token> for TokenLight`. -/
def TokenLight.ofToken (t : Token) : TokenLight :=
  { index := t.index, ticker := t.ticker, name := t.name, details := t.details
    embeddedMedia := t.embeddedMedia.isSome, media := t.media, attachments := t.attachments
    reserves := t.reserves.isSome }

/-- Assignments of one asset, summed: what an operation needs, or what its inputs hold
(`AssignmentsCollection`). -/
structure AssignmentsCollection where
  fungible : Nat := 0
  nonFungible : Bool := false
  inflation : Nat := 0
  link : Bool := false
  mint : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace AssignmentsCollection

def add (c : AssignmentsCollection) : Assignment → AssignmentsCollection
  | .fungible n => { c with fungible := c.fungible + n.toNat }
  | .nonFungible => { c with nonFungible := true }
  | .inflationRight n => { c with inflation := c.inflation + n.toNat }
  | .linkRight => { c with link := true }
  | .mintRight => { c with mint := c.mint + 1 }
  | .any => c

def ofList (l : List Assignment) : AssignmentsCollection := l.foldl add {}

/-- `enough`: what is held covers what is needed (a UDA token must match exactly). -/
def enough (have_ need : AssignmentsCollection) : Bool :=
  have_.fungible ≥ need.fungible && have_.nonFungible == need.nonFungible &&
  have_.inflation ≥ need.inflation && (!need.link || have_.link) && have_.mint ≥ need.mint

/-- What remains after paying `need` (`change`). -/
def change (have_ need : AssignmentsCollection) : AssignmentsCollection :=
  { fungible := have_.fungible - need.fungible, nonFungible := false
    inflation := have_.inflation - need.inflation, link := false
    mint := have_.mint - need.mint }

end AssignmentsCollection

/-- Extra data of a witness recipient: the sats of its output, and the blinding
(forbidden for proxy recipients, whose blinding is derived from both keys). -/
structure WitnessData where
  amountSat : Nat
  blinding : Option UInt64 := none
  deriving DecidableEq, Repr, Inhabited

/-- One recipient of a send (`Recipient`). -/
structure Recipient where
  recipientId : String
  witnessData : Option WitnessData := none
  assignment : Assignment
  /-- Empty: the consignment is exchanged out of band. -/
  transportEndpoints : List String := []
  publicKey : Option String := none
  encryption : Encryption := .required
  expirationTimestamp : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- What a receive returns (`ReceiveData`). -/
structure ReceiveData where
  invoice : String
  recipientId : String
  expirationTimestamp : Nat
  batchTransferIdx : Nat
  publicKey : String
  address : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- A transport endpoint (`rpc://` or `rpcs://` proxy). -/
structure TransportEndpoint where
  endpoint : String
  transportType : TransportType := .jsonRpc
  deriving DecidableEq, Repr, Inhabited

/-- A recipient proxy of a transfer as `list_transfers` shows it (`TransferTransportEndpoint`). -/
structure TransferTransportEndpoint where
  endpoint : String
  transportType : TransportType := .jsonRpc
  /-- The consignment went through it. -/
  used : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A transfer as `list_transfers` shows it (`Transfer`). -/
structure TransferView where
  idx : Nat
  batchTransferIdx : Nat
  createdAt : Int
  updatedAt : Int
  status : TransferStatus
  requestedAssignment : Option Assignment
  assignments : List Assignment
  kind : TransferKind
  txid : Option Txid
  recipientId : Option String
  receiveUtxo : Option Outpoint
  changeUtxos : List Outpoint
  expirationTimestamp : Option Nat
  /-- The receive amount policy of a receive; none for other transfers. -/
  receiveAmountPolicy : Option ReceiveAmountPolicy := none
  /-- The recipient proxies, in row order. -/
  transportEndpoints : List TransferTransportEndpoint := []
  /-- HTTP URL of the sender proxy, where the ACK goes. -/
  senderTransportEndpoint : Option String := none
  invoiceString : Option String := none
  /-- The consignment file, when it is on disk. -/
  consignmentPath : Option String := none
  /-- The unsigned PSBT file of an outgoing transfer, when it is on disk. -/
  psbtPath : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- A wallet UTXO (`Utxo`). -/
structure Utxo where
  outpoint : Outpoint
  btcAmount : Nat
  /-- Colored keychain output. -/
  colorable : Bool
  /-- Its transaction exists: false for the wallet's own outputs registered before their
  broadcast and for a received output whose transaction was replaced before confirming. -/
  exists_ : Bool
  /-- Derivation index of its script; none while BDK does not know its transaction. -/
  derivationIndex : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- An allocation as `list_unspents` shows it (`RgbAllocation`). -/
structure RgbAllocation where
  assetId : Option String
  assignment : Assignment
  settled : Bool
  deriving DecidableEq, Repr, Inhabited

structure Unspent where
  utxo : Utxo
  rgbAllocations : List RgbAllocation
  pendingBlinded : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An input of an inspected PSBT (`PsbtInputInfo`). -/
structure PsbtInputInfo where
  outpoint : Outpoint
  amountSat : Nat
  isMine : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An output of an inspected PSBT (`PsbtOutputInfo`). -/
structure PsbtOutputInfo where
  /-- None for an `OP_RETURN` output. -/
  address : Option String
  scriptPubkeyHex : String
  amountSat : Nat
  isOpReturn : Bool
  isMine : Bool
  deriving DecidableEq, Repr, Inhabited

/-- What `inspect_psbt` shows of a PSBT (`PsbtInspection`). -/
structure PsbtInspection where
  txid : Txid
  inputs : List PsbtInputInfo
  outputs : List PsbtOutputInfo
  totalInputSat : Nat
  totalOutputSat : Nat
  /-- Inputs less outputs, 0 when the outputs hold more. -/
  feeSat : Nat
  signatureCount : Nat
  sizeVbytes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Height and time of the block that confirms a transaction (`BlockTime`). -/
structure BlockTime where
  height : Nat
  timestamp : Int
  deriving DecidableEq, Repr, Inhabited

/-- A transaction of the wallet as `list_transactions` shows it (`Transaction`). -/
structure Transaction where
  transactionType : TransactionType
  txid : Txid
  /-- Sats of its outputs to the wallet's scripts. -/
  received : Nat
  /-- Sats of the wallet's outputs it spends. -/
  sent : Nat
  fee : Nat
  /-- Its block, none while unconfirmed. -/
  confirmationTime : Option BlockTime
  deriving DecidableEq, Repr, Inhabited

/-- An allocation the wallet tracks (`LocalRgbAllocation`). -/
structure LocalRgbAllocation where
  assetId : Option String
  assignment : Assignment
  /-- Status of the allocation's batch transfer. -/
  status : TransferStatus
  /-- The coloring puts state on the TXO (receive, issue or change). -/
  incoming : Bool
  txoSpent : Bool
  deriving DecidableEq, Repr, Inhabited

namespace LocalRgbAllocation

/-- Settled: an incoming allocation on an unspent TXO of a settled transfer, or an
outgoing one on a spent TXO whose transfer waits for confirmations. -/
def settled (a : LocalRgbAllocation) : Bool :=
  a.status != .failed &&
    ((!a.txoSpent && a.incoming && a.status == .settled) ||
      (a.txoSpent && !a.incoming && a.status == .waitingConfirmations))

/-- Future: incoming, on an unspent TXO, neither failed nor settled. -/
def future (a : LocalRgbAllocation) : Bool :=
  !a.txoSpent && a.incoming && a.status != .failed && !a.settled

/-- Held: incoming, on an unspent TXO, not failed. -/
def held (a : LocalRgbAllocation) : Bool := a.incoming && !a.txoSpent && a.status != .failed

end LocalRgbAllocation

/-- `refresh` filter entry: a status and a direction. -/
structure RefreshFilter where
  status : RefreshTransferStatus
  incoming : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Result of an operation's `_end` (`OperationResult`). -/
structure OperationResult where
  txid : Txid
  batchTransferIdx : Nat
  entropy : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Details of a send begin (`SendDetails`). -/
structure SendDetails where
  /-- The fascia file, to inspect before signing. -/
  fasciaPath : String
  minConfirmations : Nat
  /-- Entropy of the MPC commitment. -/
  entropy : UInt64
  isDonation : Bool
  deriving DecidableEq, Repr, Inhabited

/-- What `send_begin` returns (`SendBeginResult`): the PSBT to sign, the batch transfer (none
after a dry run) and the details. -/
structure SendBeginResult where
  psbt : Psbt
  batchTransferIdx : Option Nat
  details : SendDetails
  deriving DecidableEq, Repr, Inhabited

/-- Details of an inflate begin (`InflateDetails`). -/
structure InflateDetails where
  fasciaPath : String
  minConfirmations : Nat
  entropy : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- What `inflate_begin` returns (`InflateBeginResult`). -/
structure InflateBeginResult where
  psbt : Psbt
  batchTransferIdx : Option Nat
  details : InflateDetails
  deriving DecidableEq, Repr, Inhabited

/-- Details of a burn begin (`BurnDetails`). -/
structure BurnDetails where
  fasciaPath : String
  minConfirmations : Nat
  entropy : UInt64
  /-- The 32-byte reason committed in the burn transition, as hex. -/
  burnReason : Option String
  deriving DecidableEq, Repr, Inhabited

/-- What `burn_begin` returns (`BurnBeginResult`). -/
structure BurnBeginResult where
  psbt : Psbt
  batchTransferIdx : Option Nat
  details : BurnDetails
  deriving DecidableEq, Repr, Inhabited

/-- Details of a link begin (`LinkDetails`). -/
structure LinkDetails where
  fasciaPath : String
  minConfirmations : Nat
  entropy : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- What `link_begin` returns (`LinkBeginResult`). -/
structure LinkBeginResult where
  psbt : Psbt
  batchTransferIdx : Option Nat
  details : LinkDetails
  deriving DecidableEq, Repr, Inhabited

/-- Details of a mint begin (`MintDetails`). -/
structure MintDetails where
  fasciaPath : String
  minConfirmations : Nat
  entropy : UInt64
  /-- The mint operation the lock commits to. -/
  opid : OpId
  deriving DecidableEq, Repr, Inhabited

/-- What `mint_begin` returns (`MintBeginResult`): a mint is always saved. -/
structure MintBeginResult where
  psbt : Psbt
  batchTransferIdx : Nat
  details : MintDetails
  deriving DecidableEq, Repr, Inhabited

/-- The TXID of a begin's PSBT. -/
def SendBeginResult.txid (r : SendBeginResult) : Txid := r.psbt.tx.txid
def InflateBeginResult.txid (r : InflateBeginResult) : Txid := r.psbt.tx.txid
def BurnBeginResult.txid (r : BurnBeginResult) : Txid := r.psbt.tx.txid
def LinkBeginResult.txid (r : LinkBeginResult) : Txid := r.psbt.tx.txid
def MintBeginResult.txid (r : MintBeginResult) : Txid := r.psbt.tx.txid

end Rgb.Lib
