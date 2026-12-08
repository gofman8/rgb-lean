import Rgb.Lib.Issue
import Rgb.Lib.StateMachine
import Rgb.Examples.States

/-!
# Wallet scenarios: setup and issuance

A regtest wallet is funded on its vanilla keychain, goes online, creates
colored UTXOs and issues assets. Each check states an rgb-lib rule.
-/

namespace Rgb.Examples.WalletScenario

open Rgb Rgb.Lib

/-- Keys of a scenario wallet on `network`, generated from entropy named by `name`. -/
def keysOf (name : String) (network : BitcoinNetwork := .regtest) : SinglesigKeys :=
  .fromKeys (generateKeys network .taproot (Digest.of "scenario/entropy" [name]).fingerprint.toNat)

def dataOf (schemas : List AssetSchema := AssetSchema.all) : WalletData :=
  { bitcoinNetwork := .regtest, maxAllocationsPerUtxo := 5, supportedSchemas := schemas }

/-- The status of batch `i` in wallet `w`. -/
def statusOf (w : Wallet) (i : Nat) : Option TransferStatus := (w.db.batch? i).map (·.status)
/-- The statuses batch `i` takes in the successive wallets `ws`, each change once. -/
def pathOf (i : Nat) (ws : List Wallet) : List TransferStatus :=
  (ws.filterMap (statusOf · i)).foldr
    (fun s acc => if acc.head? == some s then acc else s :: acc) []
/-- Batch `i` takes the statuses `expected` in the successive wallets `ws`, and they form a path
of the status machine for its side. -/
def follows (i : Nat) (ws : List Wallet) (expected : List TransferStatus) : Bool :=
  let incoming := (ws.findSome? fun w => (w.db.batch? i).map (·.incoming)).getD false
  pathOf i ws == expected && validPath incoming expected

/-- `w`'s signature on a PSBT with the default options (`sign_psbt`), as rgb-lib's tests sign
before an end; the text of the error when signing fails. -/
def _root_.Rgb.Lib.Wallet.signed (w : Wallet) (p : Psbt) : Except String Psbt :=
  (w.signPsbt (.ok p)).mapError reprStr
/-- The transaction of `w`'s signature on a PSBT; the unsigned one when signing fails. -/
def _root_.Rgb.Lib.Wallet.signedTx (w : Wallet) (p : Psbt) : Tx :=
  ((w.signPsbt (.ok p)).toOption.bind (·.extractTx.toOption)).getD p.tx

def alice0 : Wallet := (Wallet.create dataOf (keysOf "alice")).toOption.get!

-- wallet creation rules
#guard Wallet.create { dataOf with maxAllocationsPerUtxo := 0 } (keysOf "x") matches .error .noMaxAllocationsPerUtxo
#guard Wallet.create (dataOf []) (keysOf "x") matches .error .noSupportedSchemas
#guard Wallet.create { dataOf with bitcoinNetwork := .mainnet } (keysOf "x" .mainnet)
  matches .error (.cannotUseSchemaOnMainnet .ifa)
#guard (Wallet.create { dataOf [.nia, .uda, .cfa] with bitcoinNetwork := .mainnet }
  (keysOf "x" .mainnet)) matches .ok _
#guard (Wallet.create { dataOf with bitcoinNetwork := .mainnet, allowRecklessSchemas := true }
  (keysOf "x" .mainnet)) matches .ok _
-- the key checks come first: keys of another network, an xpub that does not parse
#guard Wallet.create { dataOf with maxAllocationsPerUtxo := 0 } (keysOf "x" .mainnet)
  matches .error .invalidBitcoinKeys
#guard Wallet.create (dataOf []) { keysOf "x" with accountXpubColored := "x-c" }
  matches .error (.invalidPubkey _)

/-- The script of a regtest address. -/
def scriptOf (a : String) : Script := (parseAddressStr a .regtest).toOption.getD default
/-- Fund Alice's first vanilla address with 100000 sats. -/
def fundAddr : String × Wallet := alice0.getAddress 1700000000
def fundScript : Script := scriptOf fundAddr.1
def world0 : World := { chain := (({} : Chain).fund fundScript 100000 0).1, now := 1700000000 }
def alice1 : Wallet := fundAddr.2
def online : Wallet × Online × Result Unit := alice1.goOnline world0
def alice2 : Wallet := online.1
def onl : Online := online.2.1

-- going online checks the UTXO set
#guard online.2.2 == .ok ()
#guard alice2.btcBalance.vanilla == ⟨100000, 100000, 100000⟩
-- nothing can be issued before colored UTXOs exist
#guard (alice2.issueAssetNia 1 "USDT" "Tether" 2 [1000]).map (·.2.assetId)
  == .error .insufficientAllocationSlots

/-- Create the default 5 colored UTXOs of 1000 sats. -/
def created : Wallet × World × Nat := (alice2.createUtxos world0 onl false (feeRate := 1)).toOption.get!
def alice3 : Wallet := created.1
def world1 : World := { created.2.1 with chain := created.2.1.chain.mine }

#guard created.2.2 == 5
-- the five colored UTXOs, then the vanilla change, which cannot be colored
#guard (alice3.listUnspents).map (·.utxo.colorable)
  == [true, true, true, true, true, false]
-- each with the derivation index of its script on its keychain: colored #0 to #4, vanilla #1
-- (the change) after vanilla #0 (the funding output) is spent
#guard (alice2.listUnspents).map (·.utxo.derivationIndex) == [some 0]
#guard (alice3.listUnspents).map (·.utxo.derivationIndex)
  == [some 0, some 1, some 2, some 3, some 4, some 1]
-- with up_to, enough free UTXOs means nothing to do
#guard (alice3.createUtxosBegin world1 onl true (feeRate := 1)).map (·.2.txid)
  == .error .allocationsAlreadyAvailable
-- fee rate bounds
#guard (alice3.createUtxosBegin world1 onl false (feeRate := 0)).map (·.2.txid)
  == .error (.invalidFeeRate "value under minimum 1")
#guard (alice3.createUtxosBegin world1 onl false (size := some 0) (feeRate := 1)).map (·.2.txid)
  == .error .invalidAmountZero
-- the change address is taken only when there is change
#guard (alice2.createUtxosBegin world0 onl false (some 1) (some 99800) (feeRate := 1)).map
  (fun (w, p) => (p.tx.outputs.length, w.vanillaNext)) == .ok (1, alice2.vanillaNext)
#guard (alice2.createUtxosBegin world0 onl false (some 1) (some 1000) (feeRate := 1)).map
  (fun (w, p) => (p.tx.outputs.length, w.vanillaNext)) == .ok (2, alice2.vanillaNext + 1)
-- the begin needs the wallet's session first
#guard (alice1.createUtxosBegin world1 onl false (feeRate := 0)).map (·.2.txid) == .error .offline
#guard (alice3.createUtxosBegin world1 ⟨0⟩ false (feeRate := 0)).map (·.2.txid)
  == .error .cannotChangeOnline
-- going online again keeps the session: an earlier handle stays valid
def again : Wallet × Online × Result Unit := alice3.goOnline { world1 with now := world1.now + 5 }
#guard again.2.1 == onl && again.1.checkOnline onl == .ok ()
-- a watch-only wallet cannot sign
#guard ({ alice2 with keys := alice2.keys.withoutMnemonic }.createUtxos world0 onl false)
  matches .error .watchOnly

/-! ## Issuance -/

def issued : Wallet × AssetNIA :=
  (alice3.issueAssetNia 1700000700 "USDT" "Tether" 2 [600, 400]).toOption.get!
def alice4 : Wallet := issued.1
def usdt : String := issued.2.assetId

-- two allocations on two UTXOs, the whole supply settled and spendable
#guard alice4.assetBalance usdt == .ok ⟨1000, 1000, 1000⟩
#guard ((alice4.listUnspents).filter (·.rgbAllocations.length > 0)).length == 2
#guard alice4.transferStatuses usdt == [(alice4.db.batchTransfers.getLast!.idx, .settled, .issuance)]
-- created settled, a path of the status machine
#guard follows alice4.db.batchTransfers.getLast!.idx [alice3, alice4] [.settled]
-- the contract builder lists the genesis assignments by seal: four amounts take the three empty
-- UTXOs first, then the first UTXO, whose assignment comes first
def fourAmounts : Wallet × AssetNIA :=
  (alice4.issueAssetNia world1.now "FOUR" "Four" 0 [100, 200, 300, 400]).toOption.get!
/-- The output index and amount of each asset assignment of a genesis, in order. -/
def genesisVouts (g : Genesis) : List (UInt32 × UInt64) :=
  match g.assignments.find? Schemas.osAsset with
  | some (.fungible l) => l.map fun ((s : BuilderSeal GenesisSeal), (v : RevealedValue)) =>
    match s with
    | .revealed x => (x.vout, v.v)
    | .concealed _ => (0, v.v)
  | _ => []
#guard (fourAmounts.1.stock.geneses.find? (toString ·.contractId == fourAmounts.2.assetId)).map
  genesisVouts == some [(0, 400), (2, 100), (3, 200), (4, 300)]
-- input checks, in rgb-lib's order
#guard (alice3.issueAssetNia 1 "USDT" "Tether" 2 []).map (·.2.assetId) == .error .noIssuanceAmounts
#guard (alice3.issueAssetNia 1 "USDT" "Tether" 2 [5, 0]).map (·.2.assetId)
  == .error .invalidAmountZero
#guard (alice3.issueAssetNia 1 "usdt" "Tether" 2 [5]).map (·.2.assetId)
  == .error (.invalidTicker "ticker needs to be all uppercase")
#guard (alice3.issueAssetNia 1 "USDT" "" 2 [5]).map (·.2.assetId)
  == .error (.invalidName "must contain at least one character.")
#guard (alice3.issueAssetNia 1 "USDT" "Tether" 19 [5]).map (·.2.assetId)
  == .error (.invalidPrecision "precision is too high")
-- the texts of rgb-lib's tests: the first character, then the others, then the length
#guard checkTicker "" == .error (.invalidTicker "must contain at least one character.")
#guard checkTicker "1TICKER"
  == .error (.invalidTicker "string '1TICKER' must not start with character '1'.")
#guard checkTicker "TICKER WITH SPACE" == .error (.invalidTicker
  "string 'TICKER WITH SPACE' contains invalid character ' ' at position 6.")
#guard checkTicker "TICKERWITH℧NICODE" == .error (.invalidTicker
  "string 'TICKERWITH℧NICODE' contains invalid character '℧' at position 10.")
#guard checkTicker "ABCDEFGHI" == .error (.invalidTicker "string has invalid length.")
#guard checkName "name with ℧nicode characters" == .error (.invalidName
  "string 'name with ℧nicode characters' contains invalid character '℧' at position 10.")
#guard checkName (String.ofList (List.replicate 257 'a'))
  == .error (.invalidName "string has invalid length.")
#guard checkDetails "" == .error (.invalidDetails "ident must contain at least one character")
#guard checkDetails (String.ofList (List.replicate 256 'a'))
  == .error (.invalidDetails "string has invalid length.")
#guard checkRejectListUrl ""
  == .error (.invalidRejectListUrl "must contain at least one character.")
-- a control character passes the name and URL checks; the contract builder then refuses it and
-- rgb-lib panics, at its place in each issuance
#guard checkName "Te\tther" == .ok () && checkRejectListUrl "http://x\n" == .ok ()
#guard (alice3.issueAssetNia 1 "USDT" "Te\tther" 2 [5]).map (·.2.assetId)
  == .error (.internal "invalid spec")
#guard (alice3.issueAssetNia 1 "USDT" "Te\tther" 19 [5]).map (·.2.assetId)
  == .error (.invalidPrecision "precision is too high")
#guard ((alice3.issueAssetCfa 1 "Te\tther" (some "") 2 [5]).exec {}).1.map (·.2.assetId)
  == .error (.internal "invalid name")
#guard ((alice2.issueAssetUda 1 "NFT" "Uni\tque" none 0).exec {}).1.map (·.2.assetId)
  == .error .insufficientAllocationSlots
#guard ((alice3.issueAssetUda 1 "NFT" "Uni\tque" none 0).exec {}).1.map (·.2.assetId)
  == .error (.internal "invalid spec")
#guard (alice3.issueAssetIfa 1 "INF" "Inflatable" 0 [100] [] (some "http://x\n")).map (·.2.assetId)
  == .error (.internal "invalid rejectListUrl")
def addr1 : String := "0x0000000000000000000000000000000000000001"
#guard (alice3.issueAssetBfa 1 "₿" "Bri\x7fdged" 19 2 1 addr1).map (·.2.assetId)
  == .error (.internal "invalid name")
#guard (alice3.issueAssetNia 1 "USDT" "Tether" 2 [18446744073709551615, 1]).map (·.2.assetId)
  == .error .tooHighIssuanceAmounts
-- amounts are added in order: an overflow before a zero is reported, a zero before an overflow
#guard totalIssueAmount [18446744073709551615, 1, 0] == .error .tooHighIssuanceAmounts
#guard totalIssueAmount [0, 18446744073709551615, 1] == .error .invalidAmountZero
#guard totalInflationAmount [18446744073709551615, 1, 0] 0 == .error .tooHighInflationAmounts
#guard totalInflationAmount [5] 18446744073709551615 == .error .tooHighInflationAmounts
-- each amount needs its own UTXO
#guard (alice3.issueAssetNia 1 "USDT" "Tether" 2 [1, 1, 1, 1, 1, 1]).map (·.2.assetId)
  == .error .insufficientAllocationSlots
-- a schema the wallet does not support
#guard (((Wallet.create (dataOf [.nia]) (keysOf "b")).toOption.get!.issueAssetCfa 1 "C" none 0
  [1]).exec {}).1.map (·.2.assetId)
  == .error (.unsupportedSchema .cfa)

-- UDA: one token; IFA: inflation rights need empty UTXOs; BFA: mint rights
#guard (((alice3.issueAssetUda 1 "NFT" "Unique" none 0).exec {}).1.bind fun (w, a) =>
    w.assetBalance a.assetId)
  == .ok ⟨1, 1, 1⟩
#guard ((alice3.issueAssetIfa 1 "INF" "Inflatable" 0 [100] [50] (linkRight := true)).map
  fun (_, a) => (a.initialSupply, a.maxSupply)) == .ok (100, 150)
#guard (alice3.issueAssetIfa 1 "INF" "Inflatable" 0 [] []).map (·.2.assetId)
  == .error .noIssuanceAmounts
#guard (alice3.issueAssetBfa 1 "₿" "Bridged" 0 0 1 "0x0000000000000000000000000000000000000001").map
  (·.2.assetId)
  == .error .noMintRights
#guard (alice3.issueAssetBfa 1 "₿" "Bridged" 0 2 1 "0000").map (·.2.assetId)
  == .error (.invalidEvmContractAddress "address must start with 0x")
#guard ((alice3.issueAssetBfa 1 "₿" "Bridged" 0 2 1 "0x0000000000000000000000000000000000000001").map
  fun (w, a) => ((w.listUnspents).filter
    (·.rgbAllocations.any (·.assignment == .mintRight))).length == 2 &&
    a.knownCirculatingSupply == 0) == .ok true
-- the bridge contract address is read as its 20 bytes, from hex of either case, and shown as
-- lowercase hex
def bridgeAddr : String := "0x" ++ String.ofList (List.replicate 38 '0') ++ "Ff"
#guard ((alice3.issueAssetBfa 1 "₿" "Bridged" 0 2 1 bridgeAddr).map (·.2.bridgeLocation))
  == .ok (.evm ⟨1, "0x" ++ String.ofList (List.replicate 38 '0') ++ "ff"⟩)
-- the contract an asset is linked from: its id must read as a contract id (before the amounts),
-- then, unless the contract checks are skipped, it must be a known asset of a schema with links
#guard (alice4.issueAssetIfa 1 "INF" "Inflatable" 0 [] [] (linkedFrom := some "garbage")).map
  (·.2.assetId) == .error (.invalidContractId "garbage")
#guard (alice4.issueAssetBfa 1 "₿" "Bridged" 0 0 1 addr1 (linkedFrom := some "garbage")).map
  (·.2.assetId) == .error (.invalidContractId "garbage")
#guard (alice4.issueAssetIfa 1 "INF" "Inflatable" 0 [100] [] (linkedFrom := some usdt)).map
  (·.2.assetId) == .error (.invalidLinkedContract usdt "schema Nia doesn't support links")
#guard (alice4.issueAssetIfa 1 "INF" "Inflatable" 0 [100] [] (linkedFrom := some "rgb:x")).map
  (·.2.assetId) == .error (.invalidContractId "rgb:x")
-- the id read without its prefix and dashes, then named by its text
#guard (alice4.issueAssetIfa 1 "INF" "Inflatable" 0 [100] [] (linkedFrom := some "0000-abcd")).map
  (·.2.assetId) == .error (.unknownLinkedContract "rgb:0000abcd")
#guard ((alice4.issueAssetIfa 1 "INF" "Inflatable" 0 [100] [] (linkedFrom := some "0000-abcd")
  (skipContractChecks := true)).bind fun (w, a) => w.getAssetMetadata a.assetId).map
  (·.linkedFromContract) == .ok (some "rgb:0000abcd")
#guard ((alice4.issueAssetBfa 1 "₿" "Bridged" 0 2 1 addr1 (linkedFrom := some "0000-abcd")
  (skipContractChecks := true)).bind fun (w, a) => w.getAssetMetadata a.assetId).map
  (·.linkedFromContract) == .ok (some "rgb:0000abcd")

/-! ## Balances and listings -/

-- the balance of an asset the wallet does not know is refused
#guard alice4.assetBalance "rgb:none" == .error (.assetNotFound "rgb:none")
/-- Alice with an NIA and a UDA asset. -/
def alice4u : Wallet :=
  ((alice4.issueAssetUda 1700000800 "NFT" "Unique" none 0).exec {}).1.toOption.get!.1
-- assets are listed by schema: each schema asked for once, whatever the order or repetition, and
-- every schema for an empty filter
#guard alice4u.listAssets [.uda, .nia, .uda] == alice4u.listAssets [.nia, .uda]
#guard ((alice4u.listAssets [.nia, .uda]).cfa,
  (alice4u.listAssets [.nia, .uda]).nia.map (·.length))
  == (none, some 1)
#guard (alice4u.listAssets).nia.map (·.map (·.assetId)) == some [usdt]
#guard ((alice4u.listAssets).uda.map (·.length), (alice4u.listAssets).cfa) == (some 1, some [])

/-! ## Pending vanilla transactions -/

-- a non-dry-run begin reserves its inputs until it ends or is aborted
def pendingUtxos : Wallet × Psbt :=
  (alice2.createUtxosBegin world0 onl false (feeRate := 1)).toOption.get!
#guard (pendingUtxos.1.listPendingVanillaTxs).map (·.2) == [.createUtxos]
-- reserved inputs cannot be used by another begin
#guard (pendingUtxos.1.createUtxosBegin world0 onl false (feeRate := 1)).map (·.2.txid)
  matches .error (.insufficientBitcoins _ _)
#guard ((pendingUtxos.1.abortPendingVanillaTx pendingUtxos.2.txid world0.now).map
  (·.listPendingVanillaTxs)) == .ok []
#guard (alice2.abortPendingVanillaTx pendingUtxos.2.txid world0.now).map (·.coloredNext)
  == .error .cannotAbortPendingVanillaTx

-- ending it again counts as its broadcast once the chain knows the transaction, in the mempool
-- or mined (`broadcast_tx`)
/-- Alice's signature on the pending PSBT. -/
def signedUtxos : Except String Psbt := pendingUtxos.1.signed pendingUtxos.2
def ended : Wallet × World × Nat :=
  (pendingUtxos.1.createUtxosEnd world0 onl signedUtxos).toOption.get!
#guard ended.2.2 == 5 && ended.1.listPendingVanillaTxs == []
#guard (ended.1.createUtxosEnd ended.2.1 onl signedUtxos).map (·.2.2) == .ok 5
#guard (ended.1.createUtxosEnd { ended.2.1 with chain := ended.2.1.chain.mine } onl
  signedUtxos).map (·.2.2) == .ok 5
-- the end needs the wallet's session too, before it reads the PSBT
#guard (ended.1.createUtxosEnd ended.2.1 ⟨0⟩ signedUtxos).map (·.2.2)
  == .error .cannotChangeOnline
#guard (ended.1.createUtxosEnd ended.2.1 ⟨0⟩ (.error psbtParseError)).map (·.2.2)
  == .error .cannotChangeOnline

/-! ## Fee rates the node refuses -/

/-- Alice's first vanilla address holds 10 000 000 sats. -/
def richWorld : World := { chain := (({} : Chain).fund fundScript 10000000 0).1, now := 1700000000 }
/-- The address of a key outside the wallets. -/
def payee : String := "bcrt:wpkh:payee"
/-- The fee rate of a `send_btc` to `payee`, if it is broadcast. -/
def sendAt (world : World) (rate : Nat) : Result Nat :=
  (alice2.sendBtc world onl payee 1000 rate).map fun (_, w, t) =>
    let tx := (w.chain.findTx? t).get!
    (w.chain.inputValue tx - tx.totalOut) / tx.vsize

-- a node refuses a fee rate above its `maxfeerate` (10 000 sat/vB by default)
#guard sendAt richWorld 10000 == .ok 10000
#guard sendAt richWorld 20000 matches .error (.maxFeeExceeded _)
-- and a mempool can refuse one below its minimum
#guard sendAt { richWorld with chain := { richWorld.chain with minFeeRate := 5 } } 2
  matches .error (.minFeeNotMet _)

/-! ## Draining -/

-- BDK's coin selection refuses inputs that do not pay the fee without the output, needing that
-- fee; then an output below dust once its own fee is paid, needing the dust limit and with what
-- is left after the whole fee available
#guard (alice2.drainTo world0 onl payee 1450).map (·.2.2)
  == .error (.insufficientBitcoins 100050 100000)
#guard (alice2.drainTo world0 onl payee 891).map (·.2.2) == .error (.insufficientBitcoins 294 208)
#guard (alice2.drainTo world0 onl payee 890).map (fun (_, w, t) => (w.chain.findTx? t).isSome)
  == .ok true

/-! ## Coinbase maturity -/

/-- A block whose coinbase pays 50 000 sats to Alice's next vanilla address. -/
def cbAddr : String × Wallet := alice2.getAddress 1700000000
def cbMined : Chain × Outpoint := world0.chain.mineTo (scriptOf cbAddr.1) 50000
/-- The world `blocks` blocks after the coinbase's. -/
def cbWorld (blocks : Nat) : World := { world0 with chain := cbMined.1.mineN blocks }

-- an immature coinbase output counts in the future balance only
#guard (cbAddr.2.getBtcBalance (cbWorld 98) (some onl) false).map (·.2.vanilla)
  == .ok ⟨100000, 150000, 100000⟩
#guard (cbAddr.2.getBtcBalance (cbWorld 99) (some onl) false).map (·.2.vanilla)
  == .ok ⟨150000, 150000, 150000⟩
-- the coin selection of `send_btc` and `drain_to` skips it until then
#guard (cbAddr.2.sendBtc (cbWorld 98) onl payee 120000 1).map (·.2.2)
  matches .error (.insufficientBitcoins _ 100000)
#guard (cbAddr.2.sendBtc (cbWorld 99) onl payee 120000 1).map (·.2.2) matches .ok _
#guard (cbAddr.2.drainTo (cbWorld 98) onl payee 1).map
  (fun (_, w, t) => (w.chain.findTx? t).map (·.inputs.length)) == .ok (some 1)
-- `create_utxos` spends every vanilla UTXO, so the mempool refuses its transaction until then
#guard (cbAddr.2.createUtxosBegin (cbWorld 98) onl false (feeRate := 1)).map
  (·.2.tx.inputs.length) == .ok 2
#guard (cbAddr.2.createUtxos (cbWorld 98) onl false (feeRate := 1)).map (·.2.2)
  == .error (.failedBroadcast
    s!"Electrum error: {(BroadcastError.prematureCoinbaseSpend cbMined.2).reason}")
#guard (cbAddr.2.createUtxos (cbWorld 99) onl false (feeRate := 1)).map (·.2.2) == .ok 5

/-! ## Backup info -/

/-- The time of a wallet's last operation, which a later backup must follow. -/
def lastOp (w : Wallet) : Nat := w.db.backupInfo.lastOperationTimestamp
def later : World := { world0 with now := world0.now + 7 }
-- getting an address, ending a vanilla transaction, a begin that reserves its inputs and an
-- abort each make a backup required, at their time
#guard lastOp (alice0.getAddress 1700000003).2 == 1700000003
#guard (alice2.createUtxos later onl false).map (lastOp ·.1) == .ok later.now
#guard (alice2.sendBtc later onl payee 1000 1).map (lastOp ·.1) == .ok later.now
#guard (alice2.drainTo later onl payee 1).map (lastOp ·.1) == .ok later.now
#guard (alice2.createUtxosBegin later onl false (feeRate := 1)).map (lastOp ·.1) == .ok later.now
#guard (pendingUtxos.1.abortPendingVanillaTx pendingUtxos.2.txid later.now).map lastOp
  == .ok later.now
-- a dry run does not
#guard (alice2.createUtxosBegin later onl false (feeRate := 1) (dryRun := true)).map (lastOp ·.1)
  == .ok (lastOp alice2)

/-! ## The consistency check of going online -/

/-- An output to Alice's colored address #10, which another wallet spends before she sees it. -/
def unseen : Chain × Outpoint := world1.chain.fund (alice3.coloredScript 10) 700 77
def spentUnseen : World :=
  let spend := unseen.1.ownerSigned (mkTx [unseen.2] [⟨600, .p2wpkh "x"⟩])
  { world1 with chain := ((unseen.1.broadcast spend).toOption.get!).mine }
/-- Whether going online in `world` leaves a row for that output. -/
def registers (world : World) (skip : Bool := false) : Bool :=
  (alice3.goOnline world skip).1.db.txos.any (·.outpoint == unseen.2)
-- only unspent outputs are synced: a spent one gets no row and no inconsistency
#guard (alice3.goOnline spentUnseen).2.2 == .ok () && !registers spentUnseen
#guard registers { world1 with chain := unseen.1 }
-- the sync is part of the consistency check: skipped, nothing is synced
#guard !registers { world1 with chain := unseen.1 } (skip := true)
/-- That output unspent, and one of Alice's UTXOs spent by another wallet. -/
def stolenWorld : World :=
  let thief :=
    unseen.1.ownerSigned (mkTx [(alice3.db.txos.head!).outpoint] [⟨500, .p2wpkh "thief"⟩])
  { world1 with chain := (unseen.1.broadcast thief).toOption.get! }
-- a failed check leaves the wallet online, without the rows its sync added
#guard (alice3.goOnline stolenWorld).2.2 matches .error (.inconsistency _)
-- it lists the outpoints spent elsewhere as rgb-lib's `Debug` of their texts
#guard (alice3.goOnline stolenWorld).2.2 == .error (.inconsistency
  s!"spent bitcoins with another wallet: [\"{(alice3.db.txos.head!).outpoint}\"]")
#guard !registers stolenWorld && (alice3.goOnline stolenWorld).1.checkOnline onl == .ok ()

/-- Where a receiver keeps a consignment handed over out of band. -/
def oobPath : String := "/oob/consignment.rgb"

/-- The world with consignment `c` handed over out of band as the file at `oobPath`. -/
def handOver (w : World) (c : Consignment) : World :=
  { w with fs := w.fs.write oobPath (.rgb (c.save true) 1000) }

/-- The consignment of the first asset of the operation an end reports, read back from the
operation's directory. -/
def sentOf (e : Wallet × World × OperationResult) : Consignment :=
  (((e.2.1.filesOf e.1.fingerprint).sentConsignments e.2.2.txid).headD default).2

/-- The operation of `t` that wallet `w` prepared, read back from its directory. -/
def opOf (w : Wallet) (t : Txid) : PendingOp := (w.operation? t).getD default

/-- What a begin returns: its PSBT names its operation. -/
class BeginOf (α : Type) where
  psbtOf : α → Psbt
instance : BeginOf SendBeginResult := ⟨(·.psbt)⟩
instance : BeginOf InflateBeginResult := ⟨(·.psbt)⟩
instance : BeginOf BurnBeginResult := ⟨(·.psbt)⟩
instance : BeginOf LinkBeginResult := ⟨(·.psbt)⟩
instance : BeginOf MintBeginResult := ⟨(·.psbt)⟩

/-- The operation a begin prepared, read back from the wallet's directory. -/
def begunOp {α : Type} [BeginOf α] (b : Wallet × α) : PendingOp :=
  opOf b.1 (BeginOf.psbtOf b.2).txid

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.WalletScenario
