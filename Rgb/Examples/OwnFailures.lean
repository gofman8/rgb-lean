import Rgb.Examples.Lifecycle
import Rgb.Examples.ProxyTransfer
import Rgb.Examples.Mint

/-!
# Scenario: failures of the wallet's own storage and HTTP clients

A wallet database that refuses every statement fails opening a wallet and a backup with
sea-orm's error, writing nothing; dropping the wallet still releases its directory. An HTTP client
that cannot be built fails a proxy or EVM call where rgb-lib builds the client with `?`, and
counts as a proxy that does not answer where rgb-lib skips such a proxy.
-/

namespace Rgb.Examples.OwnFailuresScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.LifecycleScenario
open Rgb.Examples.ProxyTransferScenario

/-- sea-orm's text for a database the disk fails. -/
def ioErr : String := "Execution Error: disk I/O error"
/-- reqwest's text for a client it cannot build. -/
def noTls : String := "builder error"
/-- The world with the database of Lena's wallet directory refusing every statement. -/
def broken (w : World) : World := { w with brokenDatabases := [(dir1, ioErr)] }
/-- The world where no HTTP client can be built. -/
def unbuilt (w : World) : World := { w with clientBuildError := some noTls }

/-! ## The wallet database -/

-- creating and loading the wallet open its database
#guard errorOf (Wallet.new dataOf k1) (broken disk) == some (.database ioErr)
#guard errorOf (Wallet.load "/data" fp1 k1.mnemonic) (broken closed1) == some (.database ioErr)
-- a backup updates the backup info first: it fails, and writes no backup file
#guard let (r, w) := (w1.backup "/bak/w1.rgb" "pw" salt nonce).exec (broken new1.2)
  r.map (fun _ => ()) == .error (.database ioErr) && !w.fs.exists_ "/bak/w1.rgb"
-- dropping the wallet releases its directory
#guard !(w1.close (broken new1.2)).fs.locks.contains dir1

/-! ## HTTP clients -/

-- a receive skips each proxy it cannot check, then has none to reserve the invoice on
#guard (TransferScenario.bob1.blindReceive (unbuilt wp) none (.fungible 10) exp [endpoint]
    (online := some TransferScenario.bobO)).map (·.2.2.recipientId)
  == .error .noValidTransportEndpoint
-- a send finds no usable proxy of its recipient
#guard (aliceBegin TransferScenario.alice5 (unbuilt wR) [toBobP]).map (·.2.txid)
  == .error (.invalidTransportEndpoints "no valid transport endpoints")
-- the end of a begun send fails building the client of its sender proxy
#guard (begunP.1.sendEnd (unbuilt wR) TransferScenario.aliceO (begunP.1.signed begunP.2.psbt)).map
    (·.2.2)
  == .error (.restClientBuild noTls)
-- a refresh lists no transfer on the proxy it cannot ask: the receive keeps waiting
#guard (refreshed bobR (unbuilt wS) TransferScenario.bobO).2.2
  == [(inv1.batchTransferIdx, ⟨none, none⟩)]
-- going online builds the client of each EVM chain of a wallet supporting BFA
#guard (MintScenario.issuedB.1.goOnline (unbuilt MintScenario.wm0)
    (evmChains := MintScenario.chains)).2.2 == .error (.restClientBuild noTls)
#guard (MintScenario.issuedB.1.goOnline (unbuilt MintScenario.wm0)).2.2 == .ok ()

end Rgb.Examples.OwnFailuresScenario
