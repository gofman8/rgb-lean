import Rgb.Lib.Lifecycle
import Rgb.Examples.Contracts
import Rgb.Examples.Lifecycle

/-!
# Opening a wallet made by an older rgb-lib

Wallet directories whose database lacks some of rgb-lib's migrations, opened again: the
migrations run in order, each recorded; outgoing operations from before the proxy protocol fail,
old outgoing asset transfers get their transition, and consignment files saved under their
legacy names get the `.rgb` extension. A database of a newer rgb-lib is refused.
-/

namespace Rgb.Examples.UpgradeScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
  Rgb.Examples.ContractsScenario Rgb.Examples.LifecycleScenario

/-- `world` with the database file of `dir` holding what `f` makes of the wallet it holds. -/
def rewriteDb (world : World) (dir : String) (f : Wallet → Wallet) : World :=
  match ((Lifecycle.readDb dir).exec world).1 with
  | .ok (some w) => ((Lifecycle.writeDb dir (f w)).exec world).2
  | _ => world

def proxyV1 : String := "m20261020_142324_proxy_v1"
/-- `w` with the migration record `names`; a record without the proxy protocol has no TXO reserved
by a colored operation: an rgb-lib writing such a record reserves TXOs for wallet transactions
only. -/
def recorded (names : List String) (w : Wallet) : Wallet :=
  let reserved := if names.contains proxyV1 then w.db.reserved
    else w.db.reserved.filter (·.forColored.isNone)
  { w with db := { w.db with migrations := names, reserved } }

/-- The wallet the database file of `dir` holds in `world`. -/
def storedIn (world : World) (dir : String) : Option Wallet :=
  match ((Lifecycle.readDb dir).exec world).1 with
  | .ok w => w
  | .error _ => none

/-- The migrations before `m`. -/
def before (m : String) : List String := migrationNames.takeWhile (· != m)
def transition : String := "m20261020_142840_asset_transfer_transition"

/-! ## The migration record -/

-- a new wallet's database has every migration, in rgb-lib's order
#guard w1.db.migrations == migrationNames
#guard (storedIn closed1 dir1).map (·.db.migrations) == some migrationNames
#guard Upgrade.pendingMigrations {} == .ok []
#guard Upgrade.pendingMigrations { migrations := [] } == .ok migrationNames
-- a database of a newer rgb-lib, with a migration this one does not have, is refused before any
-- step changes it; the wallet stays closed
def future : String := "m20270101_000000_future"
def newer : World := rewriteDb closed1 dir1 (recorded (migrationNames ++ [future]))
def newerErr : Error := .database ("Custom Error: " ++ Upgrade.missingMigration future)
#guard errorOf (Wallet.new dataOf k1) newer == some newerErr
#guard errorOf (Wallet.load "/data" fp1 none) newer == some newerErr
#guard (((Wallet.new dataOf k1).exec newer).2.fs.get? (Backup.join dir1 Backup.dbFile)) ==
  newer.fs.get? (Backup.join dir1 Backup.dbFile)
#guard errorOf (Wallet.new dataOf k1) ((Wallet.new dataOf k1).exec newer).2 == some newerErr
-- a database lacking migrations is brought up to date and its record written back
def behind : World := rewriteDb closed1 dir1 (recorded (migrationNames.take 12))
def caughtUp : Wallet × World := opened (Wallet.new dataOf k1) behind
#guard caughtUp.1.db.migrations == migrationNames
#guard (storedIn caughtUp.2 dir1).map (·.db.migrations) == some migrationNames
-- `MultisigWallet::new` on an existing directory runs them too
def msBehind : World := rewriteDb msClosed msDir (recorded (migrationNames.take 12))
#guard ((msKeys.newWallet msData).exec msBehind).1.map (·.db.migrations) == .ok migrationNames
#guard (storedIn ((msKeys.newWallet msData).exec msBehind).2 msDir).map (·.db.migrations)
  == some migrationNames
#guard errorOf (msKeys.newWallet msData) (rewriteDb msClosed msDir
  (recorded (migrationNames ++ [future]))) == some newerErr
-- `load` runs them as `new` does
#guard (opened (Wallet.load "/data" fp1 none) behind).1.db.migrations == migrationNames

/-! ## Data migrations -/

def bt (idx : Nat) (status : TransferStatus) (incoming : Bool) : DbBatchTransfer :=
  { idx, status, createdAt := 10, updatedAt := 10, incoming }
def at_ (idx batch : Nat) : DbAssetTransfer := { idx, batchTransferIdx := batch, assetId := none }
def oldDb : Db :=
  { batchTransfers := [bt 1 .settled false, bt 2 .waitingCounterparty false, bt 3 .initiated true]
    assetTransfers := [at_ 4 1, at_ 5 2]
    transfers := [{ idx := 6, assetTransferIdx := 4, incoming := some true },
                  { idx := 7, assetTransferIdx := 5, incoming := some false }]
    reserved := [{ outpoint := ⟨default, 0⟩, forVanilla := some 8 },
      { outpoint := ⟨default, 1⟩ }] }
-- the incoming flag moves to the batch transfer, from its first transfer; one without any is
-- incoming
#guard (Upgrade.incomingRework oldDb).batchTransfers.map (·.incoming) == [true, false, true]
#guard (Upgrade.incomingRework oldDb).transfers.all (·.incoming.isNone)
-- a reservation keeps its wallet transaction; one reserved for nothing goes
#guard (Upgrade.reservedTxoColored oldDb).reserved ==
  [{ outpoint := ⟨default, 0⟩, forVanilla := some 8 }]
-- outgoing operations initiated or waiting for their counterparty fail at the time of the
-- migration; incoming ones and the others keep their status
def migrated : Db := Upgrade.proxyV1 99 (Upgrade.incomingRework oldDb)
#guard migrated.batchTransfers.map (fun b => (b.status, b.updatedAt)) ==
  [(.settled, 10), (.failed, 99), (.initiated, 10)]
def initiatedOnly : Db := { oldDb with batchTransfers := [bt 1 .initiated false] }
#guard (Upgrade.proxyV1 99 initiatedOnly).batchTransfers.map (·.status) == [.failed]
-- the transition of an outgoing asset transfer: a burn when a transfer has no recipient, an
-- inflation when it has issue colorings, a transfer otherwise; incoming ones get none
def transitions : Db :=
  { batchTransfers := [bt 1 .settled false, bt 2 .settled false, bt 3 .settled false,
      bt 4 .settled true]
    assetTransfers := [at_ 5 1, at_ 6 2, at_ 7 3, at_ 8 4]
    transfers := [{ idx := 9, assetTransferIdx := 5 },
      { idx := 10, assetTransferIdx := 6, recipientId := some "r" },
      { idx := 11, assetTransferIdx := 7, recipientId := some "r" },
      { idx := 12, assetTransferIdx := 8 }]
    colorings := [⟨13, 1, 6, .issue, .fungible 5⟩, ⟨14, 1, 5, .issue, .fungible 5⟩] }
#guard (Upgrade.transitionBackfill transitions).assetTransfers.map (·.transitionType) ==
  [some .burn, some .inflate, some .transfer, none]

/-! ## Sends from before the proxy protocol -/

-- Alice burns 1 of her inflatable asset, then sends to two receives of Bob's: one send ended and
-- waiting for Bob, one begun only
def burnt : Wallet × World × OperationResult :=
  (aliceInf.1.burn wInf aliceO ifaId 1).toOption.get!
def wBurnt : World := { burnt.2.1 with chain := burnt.2.1.chain.mine }
def aliceB : Wallet := (burnt.1.refresh wBurnt aliceO).toOption.get!.1
def rcv1 : Wallet × ReceiveData :=
  received (bobIfa.blindReceive wBurnt none (.fungible 10) (wBurnt.now + 86400))
def rcv2 : Wallet × ReceiveData :=
  received (rcv1.1.blindReceive wBurnt none (.fungible 20) (wBurnt.now + 86400))
def toR (r : ReceiveData) (n : UInt64) : Recipient :=
  { recipientId := r.recipientId, assignment := .fungible n }
def s1 : Wallet × SendBeginResult :=
  (aliceB.sendBegin wBurnt aliceO [(ifaId, [toR rcv1.2 10])] false 1 1 (wBurnt.now + 3600)).toOption
    |>.get!
def t1 : Txid := s1.2.psbt.txid
def e1 : Wallet × World × OperationResult :=
  (s1.1.sendEnd wBurnt aliceO (s1.1.signed s1.2.psbt)).toOption.get!
def s2 : Wallet × SendBeginResult :=
  (e1.1.sendBegin e1.2.1 aliceO [(ifaId, [toR rcv2.2 20])] false 1 1 (wBurnt.now + 3600)).toOption
    |>.get!
def t2 : Txid := s2.2.psbt.txid
def aliceS : Wallet := s2.1
def aliceDir : String := aliceS.walletDir
def batchOf (w : Wallet) (t : Txid) : Option DbBatchTransfer := w.db.batchByTxid? t false
#guard (batchOf aliceS t1).map (·.status) == some .waitingCounterparty
#guard (batchOf aliceS t2).map (·.status) == some .initiated
/-- The kinds `list_transfers` shows for Alice's inflatable asset. -/
def kinds (w : Wallet) (world : World) : Result (List TransferKind) :=
  (w.listTransfers world (.id ifaId)).map (·.map (·.kind))
#guard [TransferKind.send, .inflation, .burn].all fun k =>
  (kinds aliceS e1.2.1).toOption.any (·.contains k)
-- her wallet closed, its database taken back to before the proxy protocol
def closedS : World := aliceS.close e1.2.1
def legacyS : World := rewriteDb closedS aliceDir (recorded (before proxyV1))
-- opened again, both sends have failed, at the time of the upgrade; the other transfers keep
-- their status and the kinds stay
def upgradedS : Wallet × World := opened (Wallet.new aliceS.data aliceS.keys.singlesig?.get!) legacyS
#guard (batchOf upgradedS.1 t1).map (fun b => (b.status, b.updatedAt)) ==
  some (.failed, legacyS.now)
#guard (batchOf upgradedS.1 t2).map (fun b => (b.status, b.updatedAt)) ==
  some (.failed, legacyS.now)
#guard (upgradedS.1.db.batchTransfers.filter fun b => b.txid != some t1 &&
    b.txid != some t2).map (·.status) ==
  (aliceS.db.batchTransfers.filter fun b => b.txid != some t1 &&
    b.txid != some t2).map (·.status)
#guard kinds upgradedS.1 upgradedS.2 == kinds aliceS e1.2.1
-- ending either is refused
def onS : Wallet × Online × Result Unit := upgradedS.1.goOnline upgradedS.2
#guard onS.2.2 == .ok ()
#guard ((onS.1.sendEnd upgradedS.2 onS.2.1 (s2.1.signed s2.2.psbt)).map (·.2.2)) ==
  .error (.cannotEndTransfer (toString t2))
#guard ((onS.1.sendEnd upgradedS.2 onS.2.1 (s1.1.signed s1.2.psbt)).map (·.2.2)) ==
  .error (.cannotEndTransfer (toString t1))
-- every transfer of the upgraded wallet is legacy, without an operation key
#guard upgradedS.1.db.batchTransfers.all (·.isLegacy)
-- Bob's receives waiting for Alice, from before the proxy protocol: the upgrade keeps them
-- waiting, a refresh fails them
def bobS : Wallet := rcv2.1
def bobDir : String := bobS.walletDir
def legacyB : World :=
  rewriteDb (bobS.close e1.2.1) bobDir (recorded (before proxyV1))
def upgradedB : Wallet × World := opened (Wallet.new bobS.data bobS.keys.singlesig?.get!) legacyB
def rcvBatches (w : Wallet) : List (Option TransferStatus) :=
  [rcv1.2.batchTransferIdx, rcv2.2.batchTransferIdx].map fun i => (w.db.batch? i).map (·.status)
#guard rcvBatches bobS == [some .waitingCounterparty, some .waitingCounterparty]
#guard rcvBatches upgradedB.1 == [some .waitingCounterparty, some .waitingCounterparty]
def onB : Wallet × Online × Result Unit := upgradedB.1.goOnline upgradedB.2
def refreshedB : Wallet := ((onB.1.refresh upgradedB.2 onB.2.1).toOption.map (·.1)).getD default
#guard rcvBatches refreshedB == [some .failed, some .failed]
-- with its record complete, the begun send stays initiated and ends
def reopenedS : Wallet × World := opened (Wallet.new aliceS.data aliceS.keys.singlesig?.get!) closedS
#guard (batchOf reopenedS.1 t2).map (·.status) == some .initiated

/-! ## Transitions of old outgoing transfers -/

-- the database taken back to before the transitions were recorded: none recorded, the burn and
-- the inflation would show as sends
def noTransitions (w : Wallet) : Wallet :=
  recorded (migrationNames.erase transition)
    { w with db := { w.db with
      assetTransfers := w.db.assetTransfers.map ({ · with transitionType := none }) } }
#guard !((kinds (noTransitions aliceS) e1.2.1).toOption.any (·.contains .burn))
#guard !((kinds (noTransitions aliceS) e1.2.1).toOption.any (·.contains .inflation))
-- opened again, the migration gives each the transition it had
def backfilled : Wallet × World :=
  opened (Wallet.new aliceS.data aliceS.keys.singlesig?.get!) (rewriteDb closedS aliceDir noTransitions)
#guard kinds backfilled.1 backfilled.2 == kinds aliceS e1.2.1
#guard backfilled.1.db.assetTransfers.map (·.transitionType) ==
  aliceS.db.assetTransfers.map (·.transitionType)

/-! ## Consignment files under their legacy names -/

def contractName : String := "rgb:2abc-def"
def rcvDir : String := Backup.join (Backup.join dir1 transfersDir) "rid1"
def sendDir : String := Backup.join (Backup.join dir1 transfersDir) "txid1"
/-- `world` with the files a wallet saved before the `.rgb` extension, and others. -/
def legacyFiles (world : World) : World :=
  [ (Backup.join (Backup.join dir1 assetsDir) contractName, "contract"),
    (Backup.join (Backup.join dir1 assetsDir) (contractName ++ ".tmp1"), "partial write"),
    (Backup.join rcvDir "rcv_compose.rgbc", "received"),
    (Backup.join rcvDir "rcv_compose.valid.rgbc", "validated"),
    (Backup.join rcvDir "rcv_compose.meta.json", "meta"),
    (Backup.join (Backup.join sendDir "asset1") legacyConsignmentFile, "sent"),
    (Backup.join sendDir legacyConsignmentFile, "not in an asset directory") ].foldl
    (fun w (p, t) => withFile w p t) world
def withLegacy : World := legacyFiles closed1
/-- The files below the wallet directory, by relative path. -/
def filesOf (world : World) : List String :=
  ((world.fs.below dir1).filter fun (_, n) => n != .dir).map fun (p, _) =>
    (p.drop (dir1.length + 1)).toString
-- with the extension migration recorded, the files keep their names
#guard filesOf (opened (Wallet.new dataOf k1) withLegacy).2 == filesOf withLegacy
-- without it, they get the extension when the wallet opens: an issued contract without one,
-- a received consignment and its validated copy with the legacy one, a sent consignment in
-- its asset's directory with the legacy name
def renamed : Wallet × World :=
  opened (Wallet.new dataOf k1)
    (rewriteDb withLegacy dir1 (recorded (migrationNames.erase Upgrade.consignmentExtension)))
#guard filesOf renamed.2 ==
  ["assets/rgb:2abc-def.rgb", "assets/rgb:2abc-def.tmp1", "log", "rgb_lib_db",
   "transfers/rid1/rcv_compose.meta.json", "transfers/rid1/rcv_compose.rgb",
   "transfers/rid1/rcv_compose.valid.rgb", "transfers/txid1/asset1/consignment_out.rgb",
   "transfers/txid1/consignment_out", "wallet.lock", "wallet_manifest.json"]
#guard renamed.1.db.migrations ==
  migrationNames.erase Upgrade.consignmentExtension ++ [Upgrade.consignmentExtension]
-- a directory at a new name is the error of `rename`
def blocked : World :=
  let fs := withLegacy.fs.mkdirAll
    (Backup.join (Backup.join dir1 assetsDir) (contractName ++ ".rgb"))
  rewriteDb { withLegacy with fs } dir1
    (recorded (migrationNames.erase Upgrade.consignmentExtension))
#guard errorOf (Wallet.new dataOf k1) blocked == some (.io Backup.isADirectory)

/-! ## The legacy BDK file store -/

def bdkPath : String := Backup.join dir1 bdkDbName
def woPath : String := Backup.join dir1 (bdkDbName ++ "_watch_only")
/-- A store's text: the magic bytes, then one entry per line. -/
def storeText (entries : List String) : String := "\n".intercalate (bdkDbName :: entries)
/-- The entry of the wallet's network and public descriptors. -/
def walletEntry : String :=
  s!"network=Regtest external={(pubDesc k1).colored} internal={(pubDesc k1).vanilla}"
/-- `closed1` taken back to before BDK's data moved into the database, with the files `files`. -/
def beforeBdk (files : List (String × String)) : World :=
  files.foldl (fun w (p, t) => withFile w p t)
    (rewriteDb closed1 dir1 (recorded (before "m20260727_115821_add_bdk_tables")))
def newErr (world : World) : Option Error := errorOf (Wallet.new dataOf k1) world
def storeErr (path e : String) : Option Error :=
  some (.internal s!"cannot read legacy BDK store \"{path}\": {e}")
-- both stores imported: the highest last revealed index of each keychain wins, so no address
-- handed out before is handed out again
def bothStores : World :=
  beforeBdk
    [(bdkPath, storeText [walletEntry, "last_revealed_external=3 last_revealed_internal=1"]),
    (woPath, storeText [walletEntry, "last_revealed_external=5"])]
def imported : Wallet × World := opened (Wallet.new dataOf k1) bothStores
#guard (imported.1.coloredNext, imported.1.vanillaNext) == (6, 2)
#guard (imported.1.getAddress imported.2.now).1 == imported.1.addressOf (imported.1.vanillaScript 2)
-- committed to the database, the stores read in full are removed
#guard (storedIn imported.2 dir1).map (fun w => (w.db.hasBdkChangeset, w.coloredNext)) ==
  some (true, 6)
#guard !imported.2.fs.exists_ bdkPath && !imported.2.fs.exists_ woPath
-- no store: BDK's data is made, nothing revealed
def noStore : Wallet × World := opened (Wallet.new dataOf k1) (beforeBdk [])
#guard (noStore.1.coloredNext, noStore.1.vanillaNext, noStore.1.db.hasBdkChangeset) == (0, 0, true)
-- a store whose entries are all empty, read in full: nothing imported, the store removed
def emptyStore : Wallet × World :=
  opened (Wallet.new dataOf k1) (beforeBdk [(bdkPath, storeText [])])
#guard emptyStore.1.coloredNext == 0 && !emptyStore.2.fs.exists_ bdkPath
-- a torn store: the entries before the tear are imported and the store stays, read no more
def tornText : String := storeText [walletEntry, "last_revealed_external=3", "last_revealed_ext"]
def torn : Wallet × World := opened (Wallet.new dataOf k1) (beforeBdk [(bdkPath, tornText)])
#guard torn.1.coloredNext == 4 && torn.2.fs.exists_ bdkPath
def tornAgain : World :=
  withFile (torn.1.close torn.2) bdkPath (storeText [walletEntry, "last_revealed_external=9"])
#guard (opened (Wallet.new dataOf k1) tornAgain).1.coloredNext == 4
-- a database holding a changeset reads no store
#guard (opened (Wallet.new dataOf k1) (withFile closed1 bdkPath tornText)).1.coloredNext ==
  w1.coloredNext
-- a store failing before its first entry, too short for the magic bytes or of other magic
-- bytes, or a directory
#guard newErr (beforeBdk [(bdkPath, storeText ["garbage"])]) ==
  storeErr bdkPath "bincode error while reading entry io error: failed to fill whole buffer"
#guard newErr (beforeBdk [(bdkPath, "bdk")]) ==
  storeErr bdkPath "io error trying to read file: failed to fill whole buffer"
#guard newErr (beforeBdk [(bdkPath, "bdk_xx\nnetwork=Regtest")]) == storeErr bdkPath
  ("file has invalid magic bytes: expected=[98, 100, 107, 95, 100, 98] " ++
    "got=[98, 100, 107, 95, 120, 120]")
#guard newErr { (beforeBdk []) with fs := (beforeBdk []).fs.mkdirAll woPath } ==
  storeErr woPath "io error trying to read file: Is a directory (os error 21)"
-- the migrations stay applied, the store stays and the database holds no changeset: the store
-- is read again at the next open
def unreadable : World := ((Wallet.new dataOf k1).exec (beforeBdk [(bdkPath, "bdk")])).2
#guard (storedIn unreadable dir1).map (fun w => (w.db.migrations.length, w.db.hasBdkChangeset)) ==
  some (migrationNames.length, false)
#guard (opened (Wallet.new dataOf k1) (withFile unreadable bdkPath (storeText [walletEntry,
  "last_revealed_internal=7"]))).1.vanillaNext == 8
-- BDK's load of the changeset: the network, its genesis, then the descriptors, the external
-- one first
#guard newErr (beforeBdk [(bdkPath, storeText ["last_revealed_external=1"])]) ==
  some (.internal "loaded data is missing network type")
#guard newErr (beforeBdk [(bdkPath, storeText ["network=Testnet"])]) == some .bitcoinNetworkMismatch
#guard newErr (beforeBdk [(bdkPath, storeText ["network=Regtest"])]) ==
  some (.internal "loaded data is missing descriptor for External keychain")
/-- A store of one entry: the regtest network and the colored descriptor of `k`. -/
def coloredOnly (k : SinglesigKeys) : World :=
  beforeBdk [(bdkPath, storeText [s!"network=Regtest external={(pubDesc k).colored}"])]
#guard newErr (coloredOnly k2)
  == some (Upgrade.descriptorMismatch "External" (pubDesc k2).colored (pubDesc k1).colored)
#guard newErr (coloredOnly k1)
  == some (Upgrade.descriptorMismatch "Internal" "None" (pubDesc k1).vanilla)
-- a refused changeset is not committed: the store stays
#guard ((Wallet.new dataOf k1).exec (beforeBdk [(bdkPath, storeText ["network=Testnet"])])).2.fs
  |>.exists_ bdkPath

/-! ## The legacy filesystem stash -/

/-- `l` grouped by `key`, in the order keys first appear. -/
def grouped {α κ β : Type} [BEq κ] (l : List α) (key : α → κ) (val : α → β) :
    List (κ × List β) :=
  l.foldl (init := []) fun acc x =>
    if acc.any (·.1 == key x) then
      acc.map fun (k, vs) => if k == key x then (k, vs ++ [val x]) else (k, vs)
    else acc ++ [(key x, [val x])]
/-- The legacy stash holding what `s` holds, its witnesses with their transactions. -/
def dumpStash (s : Stock) : MemStashV0 :=
  { geneses := s.geneses.map fun g => (g.contractId, g), bundles := s.bundles
    witnesses := s.witnesses.map fun w =>
      (w.tx.txid, { pubWitness := .tx w.tx, merkleBlock := w.mpcBlock, dbcProof := w.dbcProof })
    secretSeals := s.secretSeals.map (·.2) }
/-- The legacy state of `s`: each allocation with its seal resolved on its bundle's first
witness. -/
def dumpState (s : Stock) : MemStateV0 :=
  let witness (r : AllocRow) : Option Txid := r.bundleId.bind fun b => (s.witnessIdsOf b).head?
  let assignment (r : AllocRow) : OutputAssignment :=
    { opout := r.opout, outpoint := ⟨r.sealTxid.getD ((witness r).getD default), r.vout⟩
      state := r.state, witness := witness r, bundleId := r.bundleId }
  let isData (r : AllocRow) : Bool := match r.state with
    | .data _ => true
    | _ => false
  let contract (cid : ContractId) : ContractStateV0 :=
    let rows := s.allocs.filter (·.contractId == cid)
    { globals := (s.globals.filter (·.contractId == cid)).map fun r =>
        (r.ty, { ord := r.ord, value := r.value, witness := none })
      rights := (rows.filter (·.state == .void)).map assignment
      fungibles := (rows.filter (·.state.amount?.isSome)).map assignment
      data := (rows.filter isData).map assignment }
  { witnesses := s.ords, invalidOps := s.invalidOps
    contracts := s.geneses.map fun g => (g.contractId, contract g.contractId) }
/-- The legacy indexes of `s`. -/
def dumpIndex (s : Stock) : MemIndexV0 :=
  { opBundle := s.opBundle, bundleContract := s.bundleContract
    bundleWitness := grouped s.bundleWitnesses (·.1) (·.2)
    outpointOpouts := (grouped s.outpointOpouts (·.1) (·.2)).map fun (c, l) =>
      (c, grouped l (·.1) (·.2))
    terminals := grouped s.secretOpouts (·.2.1) (·.2.2) }
/-- A `.dat` file of the legacy store. -/
def datFile (d : StrictData) : Backup.Node := .rgb ⟨[], d, none⟩ 0
def rgbDirS : String := Backup.join aliceDir rgbRuntimeDir
def retiredS : String := Backup.join aliceDir rgbRuntimeDeletingDir
/-- Alice's closed wallet taken back to before the RGB storage tables, with the legacy store of
the three files. -/
def withStore (stash : MemStashV0) (state : MemStateV0) (index : MemIndexV0) : World :=
  let world :=
    rewriteDb closedS aliceDir (recorded (before "m20261020_141856_add_rgb_storage_tables"))
  [("stash.dat", StrictData.stashV0 stash), ("state.dat", .stateV0 state),
    ("index.dat", .indexV0 index)].foldl
    (fun w (n, d) => { w with fs := w.fs.write (Backup.join rgbDirS n) (datFile d) }) world
def stashS : MemStashV0 := dumpStash aliceS.stock
def stateS : MemStateV0 := dumpState aliceS.stock
def indexS : MemIndexV0 := dumpIndex aliceS.stock
def legacyStash : World := withStore stashS stateS indexS
def openS (world : World) : Wallet × World := opened (Wallet.new aliceS.data aliceS.keys.singlesig?.get!) world
def errS (world : World) : Option Error := errorOf (Wallet.new aliceS.data aliceS.keys.singlesig?.get!) world
-- opened, the wallet has its stash back: the assets, balances and transfers of the wallet whose
-- stash stayed in the database
def fromStash : Wallet × World := openS legacyStash
#guard fromStash.1.listAssets == upgradedS.1.listAssets
#guard fromStash.1.assetBalance ifaId == upgradedS.1.assetBalance ifaId
#guard (fromStash.1.assetBalance ifaId).toOption.any (·.settled > 0)
#guard kinds fromStash.1 fromStash.2 == kinds upgradedS.1 upgradedS.2
#guard (storedIn fromStash.2 aliceDir).map (·.stock.geneses.length) ==
  some aliceS.stock.geneses.length
-- the legacy store is removed, nothing retired is left
#guard !fromStash.2.fs.exists_ rgbDirS && !fromStash.2.fs.exists_ retiredS
-- opened again, nothing runs but the removal of a retired store left behind
def leftover : World :=
  let world := fromStash.1.close fromStash.2
  { world with fs := world.fs.write (Backup.join retiredS "stash.dat") (.file "leftover") }
#guard !(openS leftover).2.fs.exists_ retiredS
#guard (openS leftover).1.assetBalance ifaId == fromStash.1.assetBalance ifaId
-- a backup leaves a retired store out
def reopenedLeft : Wallet × World := openS leftover
def leftAgain : World :=
  let fs := reopenedLeft.2.fs.write (Backup.join retiredS "stash.dat") (.file "leftover")
  { reopenedLeft.2 with fs }
def bakLeft : Wallet × World :=
  opened (reopenedLeft.1.backup "/bak/u.rgb" "pw" salt nonce) leftAgain
def restoredU : World := ((restoreBackup "/bak/u.rgb" "pw" "/restored").exec bakLeft.2).2
def restoredDirU : String := "/restored/" ++ aliceS.fingerprint
#guard restoredU.fs.exists_ (Backup.join restoredDirU Backup.dbFile)
#guard !restoredU.fs.exists_ (Backup.join restoredDirU rgbRuntimeDeletingDir)
-- the files of the store: missing, not of their type, or followed by more bytes
/-- The legacy store with `n` holding `node`, or missing. -/
def storeWith (n : String) (node : Option Backup.Node) : World :=
  let p := Backup.join rgbDirS n
  { legacyStash with fs := match node with
      | some x => legacyStash.fs.write p x
      | none => legacyStash.fs.remove p }
#guard errS (storeWith "state.dat" none) ==
  some (.internal s!"cannot load legacy RGB state: {Backup.notFound}")
#guard errS (withFile legacyStash (Backup.join rgbDirS "stash.dat") "text") ==
  some (.internal s!"cannot load legacy RGB stash: {ContainerFile.undecodable}")
#guard errS (storeWith "index.dat" (some (datFile (.stateV0 stateS)))) ==
  some (.internal s!"cannot load legacy RGB index: {ContainerFile.undecodable}")
#guard errS (storeWith "index.dat" (some (.rgb ⟨[], .indexV0 indexS, some default⟩ 0))) ==
  some (.internal s!"cannot load legacy RGB index: {ContainerFile.notEntirelyConsumed}")
-- a witness holding only its txid cannot be resolved while opening
def bareTxid : Txid := (stashS.witnesses.head?.map (·.1)).getD default
def bareStash : MemStashV0 :=
  let bare (t : Txid) (w : SealWitnessV0) : SealWitnessV0 := { w with pubWitness := .txid t }
  { stashS with witnesses := stashS.witnesses.map fun (t, w) => (t, bare t w) }
#guard errS (withStore bareStash stateS indexS) == some (.internal
  s!"cannot migrate legacy RGB witness {bareTxid}: no resolver provided for bare Txid {bareTxid}")
-- a transition's global value, or a secret seal's opout, the index places in no bundle
def strayOp : OpId := default
/-- A global value of a transition, the operation `strayOp`. -/
def strayEntry : GlobalEntry :=
  { ord := { opOrd := .transition default 0 strayOp, idx := 0 }, value := default, witness := none }
def strayGlobal : MemStateV0 :=
  let add (cs : ContractStateV0) : ContractStateV0 :=
    { cs with globals := cs.globals ++ [(default, strayEntry)] }
  { stateS with contracts := stateS.contracts.map fun (c, cs) => (c, add cs) }
def cidS : ContractId := (stateS.contracts.head?.map (·.1)).getD default
#guard errS (withStore stashS strayGlobal indexS) == some (.internal
  s!"legacy RGB index has no bundle for operation {strayOp} of contract {cidS}")
def straySecret : SecretSeal := default
#guard errS (withStore stashS stateS
    { indexS with terminals := indexS.terminals ++ [(straySecret, [⟨strayOp, default, 0⟩])] })
  ==
  some (.internal
    s!"legacy RGB index has no contract for operation {strayOp} of secret seal {straySecret}")
-- a failed migration commits nothing and keeps the store; the next open migrates it
def failedS : World :=
  ((Wallet.new aliceS.data aliceS.keys.singlesig?.get!).exec (withStore bareStash stateS indexS)).2
#guard failedS.fs.exists_ rgbDirS
#guard (storedIn failedS aliceDir).map (·.stock.geneses.isEmpty) == some true
def retried : World := { failedS with
  fs := failedS.fs.write (Backup.join rgbDirS "stash.dat") (datFile (.stashV0 stashS)) }
#guard (openS retried).1.assetBalance ifaId == fromStash.1.assetBalance ifaId

/-! ## Legacy consignment files converted -/

def gS : Genesis := (aliceS.stock.geneses.head?).getD default
def bS : TransitionBundle := (aliceS.stock.bundles.head?.map (·.2)).getD default
def conV0 : ConsignmentV0 := { transfer := false, genesis := gS, schema := default }
def tfrV0 (w : PubWitness) : ConsignmentV0 :=
  { transfer := true, genesis := gS, schema := default
    bundles := [{ pubWitness := w, anchor := default, bundle := bS }] }
def conV1 : Consignment := { transfer := false, genesis := gS }
def tfrV1 : Consignment :=
  { transfer := true, genesis := gS
    bundles := [{ tx := default, anchor := default, bundle := bS }] }
def assetsS : String := Backup.join aliceDir assetsDir
def rcvS : String := Backup.join (Backup.join aliceDir transfersDir) "rid"
def v0 (k : FileKind) (c : ConsignmentV0) : Backup.Node := .rgb (.of k (.consignmentV0 c)) 9
/-- The legacy store with V0 consignment files and others below `assets` and `transfers`. -/
def withFiles (files : List (String × Backup.Node)) : World :=
  { legacyStash with fs := files.foldl (fun fs (p, n) => fs.write p n) legacyStash.fs }
def filesS : List (String × Backup.Node) :=
  [ (Backup.join assetsS "c1.rgb", v0 .contract conV0),
    (Backup.join assetsS "c2.rgb", v0 .validContract conV0),
    (Backup.join assetsS "c3.rgb", .rgb (conV1.save false) 9),
    (Backup.join rcvS "rcv_compose.rgb", v0 .transfer (tfrV0 (.tx default))),
    (Backup.join rcvS "rcv_compose.valid.rgb", v0 .validTransfer (tfrV0 (.tx default))),
    (Backup.join rcvS "rcv_compose.meta.json", .file "{}") ]
def converted : World := (openS (withFiles filesS)).2
def loadedAt (world : World) (p : String) (transfer : Bool) : Option Consignment :=
  match world.fs.get? p with
  | some (.rgb f _) => (f.loadConsignment transfer).toOption
  | _ => none
-- contracts, validated contracts and transfers of the V0 layout are saved as plain V1 ones
#guard loadedAt converted (Backup.join assetsS "c1.rgb") false == some conV1
#guard loadedAt converted (Backup.join assetsS "c2.rgb") false == some conV1
#guard loadedAt converted (Backup.join rcvS "rcv_compose.rgb") true == some tfrV1
-- a validated transfer is removed; V1 and other files stay as they are
#guard !converted.fs.exists_ (Backup.join rcvS "rcv_compose.valid.rgb")
#guard [Backup.join assetsS "c3.rgb", Backup.join rcvS "rcv_compose.meta.json"].all fun p =>
  converted.fs.get? p == (withFiles filesS).fs.get? p
-- a transfer whose witness is a bare txid does not convert; data that does not decode as a V0
-- consignment are refused
def badTfr : String := Backup.join rcvS "rcv_compose.rgb"
#guard errS (withFiles [(badTfr, v0 .transfer (tfrV0 (.txid default)))]) == some (.internal
  (s!"cannot convert legacy RGB consignment {badTfr}: " ++
    s!"no resolver provided for bare Txid {(default : Txid)}"))
#guard errS (withFiles [(badTfr, .rgb (.of .transfer (.other [0, 7])) 9)]) == some (.internal
  s!"cannot decode legacy RGB consignment {badTfr}: {ContainerFile.undecodable}")
-- the walk of a tree is capped: an entry past the cap is refused
def capFs : Backup.Fs :=
  ["/t/a/b", "/t/a/c", "/t/d"].foldl (fun fs p => fs.write p (.file "")) {}
#guard ((Upgrade.migrateLegacyRgbFilesIn "/t" 4).exec capFs).1 == .ok ()
#guard ((Upgrade.migrateLegacyRgbFilesIn "/t" 3).exec capFs).1 ==
  .error (.internal "cannot migrate legacy RGB files: more than 3 entries found under /t")

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.UpgradeScenario
