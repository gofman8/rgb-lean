import Rgb.Examples.ReceiveChecks

/-!
# Indexer scenarios

The servers of rgb-lib's tests at their URLs: two Electrum servers, one without verbose
transactions, one of a custom signet and one whose node relays blocks only; an Esplora server;
Bitcoin Core nodes with a password, a cookie and no block filters, and without a transaction
index. `check_indexer_url`, connecting, going online again with the same or another indexer, fee
estimates and broadcasts through each protocol, syncs through a blocks-only indexer.
-/

namespace Rgb.Examples.IndexerScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Examples.ProxyTransferScenario Rgb.Examples.ReceiveChecksScenario

def electrum2Url : String := "127.0.0.1:50002"
def blockstreamUrl : String := "127.0.0.1:50003"
def signetCustomUrl : String := "127.0.0.1:50005"
def blocksOnlyUrl : String := "127.0.0.1:50006"
def esploraUrl : String := "http://127.0.0.1:8094/regtest/api"
def bitcoindUrl : String := "http://127.0.0.1:18443"
def noFiltersUrl : String := "http://127.0.0.1:18444"
def noTxindexUrl : String := "http://127.0.0.1:18445"
def proxyUrl : String := "http://127.0.0.1:3000/json-rpc"
def cookiePath : String := "/bitcoind/regtest/.cookie"
def userPass : BitcoindAuth := .userPass "user" "default_password"
def cookie : BitcoindAuth := .cookieFile cookiePath

/-- `w` with the servers of rgb-lib's tests; the default Electrum server estimates 0.0001 BTC/kB
within 6 blocks, Esplora 10 and 2 sat/vB within 1 and 10 blocks, Bitcoin Core 1500 sat/kvB within
3 blocks. -/
def withServers (w : World) : World :=
  w |>.withIndexer defaultIndexerUrl ⟨.electrum true [(6, 0.0001)], .bitcoinRegtest, false⟩
    |>.withIndexer electrum2Url (.electrs .bitcoinRegtest)
    |>.withIndexer blockstreamUrl ⟨.electrum false [], .bitcoinRegtest, false⟩
    |>.withIndexer signetCustomUrl (.electrs .bitcoinSignetCustom)
    |>.withIndexer blocksOnlyUrl { IndexerServer.electrs .bitcoinRegtest with blocksOnly := true }
    |>.withIndexer esploraUrl ⟨.esplora [(1, 10), (10, 2)], .bitcoinRegtest, false⟩
    |>.withIndexer bitcoindUrl
      ⟨.bitcoind { rpcUsers := [("user", "default_password")], feeRates := [(3, 1500)] },
       .bitcoinRegtest, false⟩
    |>.withIndexer noFiltersUrl
      ⟨.bitcoind { cookieFile := some cookiePath, blockFilters := false }, .bitcoinRegtest, false⟩
    |>.withIndexer noTxindexUrl
      ⟨.bitcoind { rpcUsers := [("user", "default_password")], txindex := false },
       .bitcoinRegtest, false⟩

def wI : World := withServers world1
def net : IndexerNet := wI.indexerNet
def check (url : String) (auth : Option BitcoindAuth := none) (n : BitcoinNetwork := .regtest) :
    Result IndexerProtocol :=
  net.checkIndexerUrl url auth n

/-! ## check_indexer_url -/

-- each protocol is detected: Bitcoin Core with credentials, else Electrum, else Esplora
#guard check bitcoindUrl userPass == .ok .bitcoind && check noFiltersUrl cookie == .ok .bitcoind
#guard check defaultIndexerUrl == .ok .electrum && check electrum2Url == .ok .electrum
#guard check esploraUrl == .ok .esplora
-- a node without credentials, or a URL of no indexer, is neither Electrum nor Esplora
#guard check bitcoindUrl == .error (.invalidIndexer "not a valid electrum nor esplora server")
#guard check proxyUrl == .error (.invalidIndexer "not a valid electrum nor esplora server")
-- credentials the node refuses, credentials sent to a URL of no node, a cookie no node writes
#guard check bitcoindUrl (BitcoindAuth.userPass "user" "wrong") == .error (.invalidIndexer
  ("cannot connect to bitcoind: Bitcoind error: JSON-RPC error: transport error: " ++
   "unexpected HTTP code: 401"))
#guard check proxyUrl userPass == .error (.invalidIndexer ("cannot connect to bitcoind: " ++
  "Bitcoind error: JSON-RPC error: transport error: Couldn't connect to host: " ++
  "Connection refused (os error 111)"))
#guard check noFiltersUrl (BitcoindAuth.cookieFile "/missing") == .error (.invalidIndexer
  "cannot connect to bitcoind: I/O error: No such file or directory (os error 2)")
-- a node needs its transaction index
#guard check noTxindexUrl userPass == .error (.invalidIndexer noTxindex)
-- the indexer must serve the wallet's network
#guard check bitcoindUrl userPass .testnet == .error (.invalidIndexer wrongChainNetText) &&
  check defaultIndexerUrl none .testnet == .error (.invalidIndexer wrongChainNetText) &&
  check esploraUrl none .testnet == .error (.invalidIndexer wrongChainNetText)
-- an Electrum server must serve verbose transactions; a custom signet one is no default signet
#guard check blockstreamUrl == .error (.invalidIndexer ("unable to retrieve information from " ++
  "the resolver (TXID: None), verbose transactions are unsupported by the provided electrum " ++
  "service"))
#guard check signetCustomUrl none .signet == .error (.invalidIndexer wrongChainNetText) &&
  check signetCustomUrl none .signetCustom == .ok .electrum

-- connecting: a server not of the config's protocol, a node not answering, block filters
#guard net.connect (.electrum "other:50001") .bitcoinRegtest
  == .error (.invalidIndexer "not a valid electrum server")
#guard net.connect (.esplora "other:50001") .bitcoinRegtest
  == .error (.invalidIndexer "not a valid esplora server")
#guard (net.connect (.bitcoind bitcoindUrl userPass) .bitcoinRegtest).map (·.blockFilters)
  == .ok true &&
  (net.connect (.bitcoind noFiltersUrl cookie) .bitcoinRegtest).map (·.blockFilters) == .ok false

/-! ## go_online -/

/-- Alice going online again in `wI`. -/
def again (cfg : IndexerConfig := defaultIndexer) (lookback : Nat := 20)
    (keys : List (String × String) := []) (w : Wallet := alice3) (world : World := wI) :
    Wallet × Online × Result Unit :=
  w.goOnline world (proxyAuthKeys := keys) (vanillaSyncLookback := lookback) (indexer := cfg)
-- the same indexer keeps the handle and replaces the other options
#guard (again (lookback := 7)).2 == (onl, .ok ()) &&
  (again (lookback := 7)).1.vanillaSyncLookback == 7
-- another indexer makes a session with a new handle; the old one is refused
def onE2 : Wallet × Online × Result Unit := again (.electrum electrum2Url)
def onEs : Wallet × Online × Result Unit := again (.esplora esploraUrl) (w := onE2.1)
def onBc : Wallet × Online × Result Unit := again (.bitcoind bitcoindUrl userPass) (w := onEs.1)
#guard onE2.2.2 == .ok () && onE2.2.1 != onl && onE2.1.checkOnline onl == .error .cannotChangeOnline
#guard onEs.2.2 == .ok () && onEs.2.1 != onE2.2.1 && onBc.2.2 == .ok () && onBc.2.1 != onEs.2.1
#guard (onBc.1.indexer.map (·.blockFilters)) == some true
-- a failed connection keeps the old session; the proxy keys are checked first
#guard (again (.electrum "other:50001")).2.2
  == .error (.invalidIndexer "not a valid electrum server") &&
  (again (.electrum "other:50001")).1.checkOnline onl == .ok ()
#guard (again (.electrum "other:50001") (keys := [("rpc://p.test/json-rpc", "zz")])).2.2
  matches .error (.invalidProxyAuthKey _)
-- a testnet wallet on any of them is on another network
def tWallet : Wallet := (Wallet.create { dataOf with bitcoinNetwork := .testnet }
  (keysOf "t" .testnet)).toOption.get!
#guard (tWallet.goOnline wI (indexer := .bitcoind bitcoindUrl userPass)).2.2
  == .error (.invalidIndexer wrongChainNetText) &&
  (tWallet.goOnline wI).2.2 == .error (.invalidIndexer wrongChainNetText) &&
  (tWallet.goOnline wI (indexer := .esplora esploraUrl)).2.2
    == .error (.invalidIndexer wrongChainNetText)
-- a handle of another session is refused
#guard (alice3.goOnline wI (skipConsistencyCheck := true)).1.checkOnline ⟨1⟩
  == .error .cannotChangeOnline
-- the session's indexer gone, the consistency check's sync fails; skipped, the session stays
def wGone : World := wI.dropIndexer defaultIndexerUrl
#guard (again (world := wGone)).2
  == (onl, .error (.indexer "Electrum error: Connection refused (os error 111)"))
#guard (alice3.goOnline wGone (skipConsistencyCheck := true)).2 == (onl, .ok ())

/-! ## Fee estimates and broadcasts per protocol -/

-- an exact target or an interpolation; a target with no estimate
#guard alice3.getFeeEstimation wI onl 6 == .ok 10 &&
  alice3.getFeeEstimation wI onl 3 == .error .cannotEstimateFees
#guard onEs.1.getFeeEstimation wI onEs.2.1 6 == .ok (50 / 9)
#guard onBc.1.getFeeEstimation wI onBc.2.1 3 == .ok 1.5 &&
  onBc.1.getFeeEstimation wI onBc.2.1 6 == .error .cannotEstimateFees
-- the target's bounds come before any call; a server gone fails the call
#guard onEs.1.getFeeEstimation (wI.dropIndexer esploraUrl) onEs.2.1 0
  == .error .invalidEstimationBlocks
#guard onEs.1.getFeeEstimation (wI.dropIndexer esploraUrl) onEs.2.1 6 == .error (.indexer
  ("Esplora error: Minreq(IoError(Os { code: 111, kind: ConnectionRefused, message: " ++
   "\"Connection refused\" }))"))
-- the fee refusals each protocol reads in a node's message
def mempoolMin : String := "mempool min fee not met, 1 < 2"
#guard IndexerView.feeRefusal .bitcoind mempoolMin "t" == some (.minFeeNotMet "t") &&
  IndexerView.feeRefusal .electrum mempoolMin "t" == some (.minFeeNotMet "t") &&
  IndexerView.feeRefusal .esplora mempoolMin "t" == none
#guard IndexerView.feeRefusal .bitcoind "max-fee-exceeded" "t" == some (.maxFeeExceeded "t") &&
  IndexerView.feeRefusal .electrum "max-fee-exceeded" "t" == none &&
  IndexerView.feeRefusal .esplora "Fee exceeds maximum configured by user" "t"
    == some (.maxFeeExceeded "t")
-- a refusal of a transaction the indexer does not know fails with the indexer's error
#guard (alice3.broadcastOn wI (mkTx [] [⟨1000, scriptOf payee⟩])).map (·.height)
  == .error (.failedBroadcast "Electrum error: Rgb.BroadcastError.noInputs")
-- a send without its sync fails at the broadcast through a server gone; with it, at the sync
#guard (alice3.sendBtc wGone onl payee 1000 1 (skipSync := true)).map (·.2.2)
  == .error (.indexer "Electrum error: Connection refused (os error 111)")
#guard (alice3.sendBtc wGone onl payee 1000 1).map (·.2.2)
  == .error (.indexer "Electrum error: Connection refused (os error 111)")

/-! ## Syncs through a blocks-only indexer -/

/-- Bob's UTXO creation waiting in the mempool, Bob online with the blocks-only server, which never
reports it. -/
def wB : World := withServers bobCreated.2.1
def bobBlocks : Wallet := (bob1.goOnline wB (indexer := .electrum blocksOnlyUrl)).1
def bobBO : Online := (bob1.goOnline wB (indexer := .electrum blocksOnlyUrl)).2.1
-- the wallet's own transaction stays, with its outputs, after a fast and a full sync
#guard ((bobBlocks.sync wB bobBO ⟨.colored, .fastSync⟩).bind fun w =>
    w.sync wB bobBO ⟨.colored, .fullSync⟩).map (fun w =>
    ((w.listUnspents.filter (·.utxo.outpoint.txid == createdTxid)).map (·.utxo.exists_)).length)
  == .ok 6
/-- Bob after syncing the witness receive's transaction, moved to the blocks-only server. -/
def wW : World := withServers bobW.2.1
def bobWBlocks : Wallet × Online × Result Unit :=
  bobWS.goOnline wW (skipConsistencyCheck := true) (indexer := .electrum blocksOnlyUrl)
-- a fast sync no longer sees the transaction: its output does not exist; back on the first server,
-- a later fast sync sees it again
def bobWGone : Wallet :=
  (bobWBlocks.1.sync wW bobWBlocks.2.1 ⟨.colored, .fastSync⟩).toOption.get!
#guard (wUtxos bobWGone).map (·.exists_) == [false]
def bobWBack : Wallet × Online × Result Unit :=
  bobWGone.goOnline (wW.setTime (wW.now + 1)) (skipConsistencyCheck := true)
#guard ((bobWBack.1.sync (wW.setTime (wW.now + 1)) bobWBack.2.1 ⟨.colored, .fastSync⟩).map
  fun w => (wUtxos w).map (·.exists_)) == .ok [true]

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.IndexerScenario
