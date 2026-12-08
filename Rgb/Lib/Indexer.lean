import Rgb.Bitcoin.Merkle
import Rgb.Lib.Error

/-!
# Indexers

A wallet goes online with an indexer (`IndexerConfig`): an Electrum or Esplora server, or a
Bitcoin Core node with its RPC credentials. Connecting checks that the server answers its
protocol, a node's indexes and that the server serves the wallet's network; `check_indexer_url`
detects the protocol of a URL. The session's indexer answers the wallet's syncs, broadcasts,
confirmations and fee estimates, each protocol in its own terms.

Every server indexes the world's one chain. The texts of the client libraries are rendered as on
Linux.
-/

namespace Rgb.Lib

/-- The protocol an indexer speaks (`IndexerProtocol`). -/
inductive IndexerProtocol where
  | bitcoind
  | electrum
  | esplora
  deriving DecidableEq, Repr, Inhabited

instance : ToString IndexerProtocol := ⟨fun
  | .bitcoind => "Bitcoind"
  | .electrum => "Electrum"
  | .esplora => "Esplora"⟩

/-- How a Bitcoin Core node is authenticated (`BitcoindAuth`). -/
inductive BitcoindAuth where
  | userPass (username password : String)
  /-- The cookie file the node writes. -/
  | cookieFile (path : String)
  deriving DecidableEq, Repr, Inhabited

/-- An indexer to go online with (`IndexerConfig`); `go_online` compares two by value. -/
inductive IndexerConfig where
  | bitcoind (url : String) (auth : BitcoindAuth)
  | electrum (url : String)
  | esplora (url : String)
  deriving DecidableEq, Repr, Inhabited

def IndexerConfig.url : IndexerConfig → String
  | .bitcoind u _ | .electrum u | .esplora u => u

def IndexerConfig.protocol : IndexerConfig → IndexerProtocol
  | .bitcoind .. => .bitcoind
  | .electrum _ => .electrum
  | .esplora _ => .esplora

/-- What the wallet's indexer answers when asked for fee estimates. -/
inductive FeeEstimates where
  /-- Esplora: its map of targets in blocks to sat/vB. -/
  | esplora (estimates : List (Nat × Rat))
  /-- Electrum: BTC/kB for the target, `-1` when it has no estimate. -/
  | electrum (btcPerKb : Rat)
  /-- Bitcoin Core (`estimatesmartfee`): the rate in sat/kvB, if it has one. -/
  | bitcoind (satPerKvb : Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A Bitcoin Core node: its RPC users, the cookie file it writes, whether its transaction and
block filter indexes are synced, and `estimatesmartfee`'s rate by target in sat/kvB. -/
structure BitcoindNode where
  rpcUsers : List (String × String) := []
  cookieFile : Option String := none
  txindex : Bool := true
  blockFilters : Bool := true
  feeRates : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- The kind of server answering at a URL. -/
inductive IndexerKind where
  | bitcoind (node : BitcoindNode)
  /-- An Electrum server; it may not serve verbose transactions; `blockchain.estimatefee` in BTC/kB
  by target, `-1` for a target not listed. -/
  | electrum (verbose : Bool) (estimates : List (Nat × Rat))
  /-- An Esplora server; `/fee-estimates` in sat/vB by target. -/
  | esplora (estimates : List (Nat × Rat))
  deriving DecidableEq, Repr, Inhabited

def IndexerKind.protocol : IndexerKind → IndexerProtocol
  | .bitcoind _ => .bitcoind
  | .electrum .. => .electrum
  | .esplora _ => .esplora

/-- A server answering at a URL: what it is, the network its genesis block (and, for Electrum, its
transactions) shows, and whether its node relays blocks only, so that it reports no mempool
transaction. -/
structure IndexerServer where
  kind : IndexerKind
  network : ChainNet
  blocksOnly : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- An Electrum server of network `n` (electrs). -/
def IndexerServer.electrs (n : ChainNet) : IndexerServer := ⟨.electrum true [], n, false⟩

/-- rgb-lib's test Electrum URL, the indexer every scenario wallet goes online with. -/
def defaultIndexerUrl : String := "127.0.0.1:50001"
def defaultIndexer : IndexerConfig := .electrum defaultIndexerUrl

/-- The user a node's cookie authenticates. -/
def cookieUser : String := "__cookie__"

/-! ## Texts -/

def noTxindex : String := "bitcoind has no synced transaction index (-txindex)"
def verboseUnsupported : String :=
  "verbose transactions are unsupported by the provided electrum service"
def wrongChainNetText : String := "resolver is for another chain-network pair"
def bitcoindUnauthorized : String := "JSON-RPC error: transport error: unexpected HTTP code: 401"
def cookieMissing : String := "I/O error: No such file or directory (os error 2)"

/-- What a client gets when no server of its protocol answers at the URL. -/
def IndexerProtocol.noAnswer : IndexerProtocol → String
  | .bitcoind =>
    "JSON-RPC error: transport error: Couldn't connect to host: Connection refused (os error 111)"
  | .electrum => "Connection refused (os error 111)"
  | .esplora =>
    "Minreq(IoError(Os { code: 111, kind: ConnectionRefused, message: \"Connection refused\" }))"

/-- `IndexerError`'s text: the protocol, then the client's. -/
def IndexerProtocol.indexerError (p : IndexerProtocol) (raw : String) : String :=
  s!"{p} error: {raw}"

/-- `unreachable_indexer_details`: an indexer that does not answer its first request. -/
def unreachableIndexerDetails (cfg : IndexerConfig) (e : String) : String :=
  match cfg with
  | .bitcoind .. => s!"cannot connect to bitcoind: {e}"
  | .electrum _ => "not a valid electrum server"
  | .esplora _ => "not a valid esplora server"

/-- What a node's refusal of a transaction says (`sendrawtransaction`'s message); the model's other
refusals are rendered by their constructor. -/
def _root_.Rgb.BroadcastError.reason : BroadcastError → String
  | .minFeeNotMet f m => s!"min relay fee not met, {f} < {m}"
  | .maxFeeExceeded .. => "Fee exceeds maximum configured by user (e.g. -maxtxfee, maxfeerate)"
  | e => reprStr e

/-! ## Connecting -/

/-- The indexers a call reaches: the server at each URL, over one chain. -/
structure IndexerNet where
  servers : List (String × IndexerServer)
  chain : Chain

/-- A session's indexer once connected: its config, and whether a node has block filters. -/
structure IndexerSession where
  config : IndexerConfig
  blockFilters : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `s` contained in `t`. -/
def hasText (t s : String) : Bool := (t.splitOn s).length > 1

namespace IndexerNet

/-- The credentials a node's client sends: the user and password, or the cookie's, which exists
when some node writes it (`BitcoindRpcClient::new`). -/
def readAuth (net : IndexerNet) : BitcoindAuth → Except String (String × String)
  | .userPass u p => .ok (u, p)
  | .cookieFile path =>
    if net.servers.any fun (_, s) => match s.kind with
        | .bitcoind n => n.cookieFile == some path
        | _ => false then .ok (cookieUser, path)
    else .error cookieMissing

/-- The server at the config's URL speaking its protocol, a node accepting its credentials; else
the client's error. -/
def answering (net : IndexerNet) (cfg : IndexerConfig) : Except String IndexerServer := do
  let found := (net.servers.lookup cfg.url).filter (·.kind.protocol == cfg.protocol)
  match cfg, found with
  | .bitcoind _ auth, some s =>
    let (u, p) ← net.readAuth auth
    match s.kind with
    | .bitcoind n =>
      if n.rpcUsers.contains (u, p) || (u == cookieUser && n.cookieFile == some p) then pure s
      else throw bitcoindUnauthorized
    | _ => throw cfg.protocol.noAnswer
  | _, some s => pure s
  | _, none => throw cfg.protocol.noAnswer

/-- `check_chain_net` of the server's resolver: the genesis hash first; an Electrum server also
fetches a transaction of the network, a custom signet one none of the default signet, and must
serve verbose transactions. -/
def _root_.Rgb.Lib.IndexerServer.checkChainNet (s : IndexerServer) (c : ChainNet) :
    Except String Unit := do
  if s.network.chainHashName != c.chainHashName then throw wrongChainNetText
  if let .electrum verbose _ := s.kind then
    if c != s.network && c == .bitcoinSignet then throw wrongChainNetText
    if !verbose then
      throw s!"unable to retrieve information from the resolver (TXID: None), {verboseUnsupported}"

/-- `get_indexer_and_resolver`: build the client (a node's credentials read, an Electrum server
answering), its first request, a node's synced indexes, then the resolver's network check. -/
def connect (net : IndexerNet) (cfg : IndexerConfig) (c : ChainNet) : Result IndexerSession := do
  if let .bitcoind _ auth := cfg then
    if let .error e := net.readAuth auth then
      throw (.invalidIndexer s!"cannot connect to bitcoind: {e}")
  if let .electrum _ := cfg then
    if (net.answering cfg).toOption.isNone then
      throw (.invalidIndexer "not a valid electrum server")
  let s ← match net.answering cfg with
    | .ok s => pure s
    | .error e =>
      throw (.invalidIndexer (unreachableIndexerDetails cfg (cfg.protocol.indexerError e)))
  let filters ← match s.kind with
    | .bitcoind n => if n.txindex then pure n.blockFilters else throw (.invalidIndexer noTxindex)
    | _ => pure false
  match s.checkChainNet c with
  | .ok () => return ⟨cfg, filters⟩
  | .error e => throw (.invalidIndexer e)

/-- `check_indexer_url`: with credentials a Bitcoin Core node, else Electrum when an Electrum server
answers, else a guess of Esplora; then `connect`, where the guess not answering is "not a valid
electrum nor esplora server". Returns the protocol. -/
def checkIndexerUrl (net : IndexerNet) (url : String) (auth : Option BitcoindAuth)
    (n : BitcoinNetwork) : Result IndexerProtocol := do
  let cfg := match auth with
    | some a => IndexerConfig.bitcoind url a
    | none =>
      if (net.answering (.electrum url)).toOption.isSome then .electrum url else .esplora url
  match net.connect cfg n.chainNet with
  | .ok _ => return cfg.protocol
  | .error (.invalidIndexer "not a valid esplora server") =>
    if auth.isNone then throw (.invalidIndexer "not a valid electrum nor esplora server")
    else throw (.invalidIndexer "not a valid esplora server")
  | .error e => throw e

end IndexerNet

/-! ## The session's indexer -/

/-- The session's server as the wallet's client reaches it, with the chain it reports. -/
structure IndexerView where
  protocol : IndexerProtocol
  server : IndexerServer
  /-- The chain as the server reports it: without the mempool if its node relays blocks only. -/
  chain : Chain

/-- The session's indexer, or its client's text for a call it does not answer. -/
def IndexerNet.reach (net : IndexerNet) (s : IndexerSession) : Except String IndexerView := do
  let srv ← net.answering s.config
  return ⟨s.config.protocol, srv,
    if srv.blocksOnly then { net.chain with mempool := [] } else net.chain⟩

/-- The session's indexer, or the error of a call it does not answer (`Error::Indexer`). -/
def IndexerNet.view (net : IndexerNet) (s : IndexerSession) : Result IndexerView :=
  match net.reach s with
  | .ok ix => .ok ix
  | .error e => .error (.indexer (s.config.protocol.indexerError e))

namespace IndexerView

/-- The server's fee estimates for `blocks` (`estimatesmartfee`, `blockchain.estimatefee`,
`/fee-estimates`). -/
def feeEstimates (ix : IndexerView) (blocks : Nat) : FeeEstimates :=
  match ix.server.kind with
  | .bitcoind n => .bitcoind (n.feeRates.lookup blocks)
  | .electrum _ es => .electrum ((es.lookup blocks).getD (-1))
  | .esplora es => .esplora es

/-- `get_tx_confirmations`: none for a transaction the server does not know, 0 in the mempool. -/
def txConfirmations (ix : IndexerView) (t : Txid) : Option Nat :=
  match ix.chain.witnessOrd t with
  | .archived => none
  | _ => some (ix.chain.confirmations t)

/-- The fee refusals `broadcast_tx` reads in a node's message, per protocol. -/
def feeRefusal (p : IndexerProtocol) (reason txid : String) : Option Error :=
  let any (l : List String) : Bool := l.any (hasText reason)
  let (minFee, maxFee) := match p with
    | .bitcoind => (["min relay fee not met", "mempool min fee not met"],
                    ["Fee exceeds maximum configured", "max-fee-exceeded"])
    | .electrum => (["min relay fee not met", "mempool min fee not met"],
                    ["Fee exceeds maximum configured"])
    | .esplora => (["min relay fee not met"], ["Fee exceeds maximum configured"])
  if any minFee then some (.minFeeNotMet txid)
  else if any maxFee then some (.maxFeeExceeded txid) else none

/-- `broadcast_tx` through the server's node (`sendrawtransaction`): a fee refusal by its message;
another refusal counts as a broadcast when the server knows the transaction, else fails with the
indexer's error. -/
def broadcast (ix : IndexerView) (c : Chain) (tx : Tx) : Result Chain :=
  match c.sendRaw tx with
  | .ok c' => .ok c'
  | .error e =>
    match feeRefusal ix.protocol e.reason (toString tx.txid) with
    | some err => .error err
    | none =>
      if (ix.txConfirmations tx.txid).isSome then .ok c
      else .error (.failedBroadcast (ix.protocol.indexerError e.reason))

end IndexerView

end Rgb.Lib
