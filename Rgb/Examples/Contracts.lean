import Rgb.Lib.Contracts
import Rgb.Lib.Operations
import Rgb.Examples.Transfer
import Rgb.Examples.Operations2

/-!
# Contract import and export, out-of-band consignment files, fee estimation, fasciae

A wallet inspects the fascia of its own operation: inputs from its stash, outputs it owns.

Then an IFA asset imported or received: what its row shows, and its known circulating supply as
transfers with inflations in their history arrive.
-/

namespace Rgb.Examples.ContractsScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario

def exported : Consignment := (alice5.contractConsignment usdt).toOption.get!
/-- The world with the directory `/exports`, and Alice's contract exported there. -/
def wDir : World := { world2 with fs := world2.fs.mkdirAll "/exports" }
def exportedTo : World × String := (alice5.exportContract wDir usdt "/exports").toOption.get!
def exportPath : String := exportedTo.2

-- the exported contract is genesis only, in a file named by the asset id without its prefix
#guard !exported.transfer && exported.bundles.isEmpty
#guard exportPath == "/exports/" ++ (usdt.drop 4).toString ++ ".rgb"
#guard (exportedTo.1.fs.get? exportPath)
  == some (.rgb (exported.save false) (Wallet.contractFileSize exported))
-- an export never overwrites a file; a trailing `/` names the same directory
#guard (alice5.exportContract exportedTo.1 usdt "/exports").map (·.2)
  == .error (.fileAlreadyExists exportPath)
#guard (alice5.exportContract wDir usdt "/exports/").map (·.2) == .ok exportPath
-- the asset is checked first, then a destination that is not a directory
#guard (bob1.exportContract wDir "rgb:none" "/nowhere").map (·.2)
  == .error (.assetNotFound "rgb:none")
#guard (alice5.exportContract wDir usdt "/nowhere").map (·.2)
  == .error (.invalidFilePath "/nowhere")
#guard (alice5.exportContract exportedTo.1 usdt exportPath).map (·.2)
  == .error (.invalidFilePath exportPath)
-- Bob imports it from that path: the asset is known, with no balance
def bobImported : Wallet := (bob1.importContract exportedTo.1 exportPath).toOption.get!.1
#guard (bobImported.listAssets).nia.map (·.map fun a => (a.assetId, a.balance))
  == some [(usdt, ⟨0, 0, 0⟩)]
#guard (bobImported.importContract exportedTo.1 exportPath) matches .error (.assetAlreadyKnown _)
/-- The exported world with node `n` at path `p`. -/
def withNode (p : String) (n : Backup.Node) : World :=
  { exportedTo.1 with fs := exportedTo.1.fs.write p n }
/-- What an import of the file at `p` holding `n` fails with, if it does. -/
def importErr (p : String) (n : Backup.Node) : Option Error :=
  match bob1.importContract (withNode p n) p with
  | .error e => some e
  | .ok _ => none
-- the path must open as a regular file, of at most 16 MiB, then load as a contract
#guard (bob1.importContract exportedTo.1 "/exports/none.rgb").map (·.1.coloredNext)
  == .error (.invalidFilePath "/exports/none.rgb")
#guard (bob1.importContract exportedTo.1 "/exports").map (·.1.coloredNext)
  == .error (.invalidFilePath "/exports")
#guard importErr "/big.rgb" (.rgb (exported.save false) (maxContractSize + 1))
  == some (.fileTooLarge "/big.rgb" maxContractSize)
#guard importErr "/max.rgb" (.rgb (exported.save false) maxContractSize) == none
#guard importErr "/notes.txt" (.file "a contract") == some (.invalidContract "/notes.txt")
-- the size is checked before the contents; a transfer container is not a contract
#guard importErr "/big.txt" (.rgb (exported.save true) (maxContractSize + 1))
  == some (.fileTooLarge "/big.txt" maxContractSize)
#guard importErr "/t.rgb" (.rgb (exported.save true) 100) == some (.invalidContract "/t.rgb")
-- a contract container holding a transfer consignment loads, and validation refuses it
#guard importErr "/c.rgb" (.rgb ({ exported with transfer := true }.save false) 100)
  == some (.consignmentValidationFailed (reprStr (Failure.custom "invalid consignment type")))
/-- Alice's contract with a global type of no value, out of the bounds of its type. -/
def unboundedContract : Consignment :=
  let globals := exported.genesis.globals.insert default []
  { exported with genesis := { exported.genesis with globals } }
-- a contract out of the bounds of its types does not load
#guard importErr "/u.rgb" (.rgb (unboundedContract.save false) 100)
  == some (.invalidContract "/u.rgb")
-- a contract of another network is refused by validation
def mainnetWallet : Wallet :=
  (Wallet.create { dataOf [.nia] with bitcoinNetwork := .mainnet } (keysOf "m" .mainnet))
    |>.toOption.get!
#guard (mainnetWallet.importContract exportedTo.1 exportPath).map (·.1.coloredNext)
  == .error (.consignmentValidationFailed
    (reprStr (Failure.contractChainNetMismatch .bitcoinMainnet)))

/-! ## Out-of-band consignment files -/

/-- Alice's transfer consignment to Bob, her contract and a text file, where Bob reads them. -/
def oobWorld : World :=
  let fs := world2.fs.write "/in/transfer.rgb" (.rgb (consignment.save true) 1000)
  let fs := fs.write "/in/contract.rgb" (.rgb (exported.save false) 100)
  let fs := fs.write "/in/unbounded.rgb" (.rgb (unboundedCons.save true) 1000)
  { world2 with fs := fs.write "/in/notes.txt" (.file "hello") }
/-- What providing the file at `p` to Bob's wallet `w` reports, or its error. -/
def provided (w : Wallet) (o : Online) (p : String) : Result (List (Nat × RefreshedTransfer)) :=
  (w.provideOutOfBandConsignment oobWorld o p).map (·.2.2)
-- from a file, the receive goes as with the consignment itself
#guard provided bob2 bobO "/in/transfer.rgb" == .ok bobGot.2.2
-- online first; then a file that loads as a transfer consignment: not a missing file, a
-- directory, bytes that do not decode or a contract
#guard provided bob2 ⟨0⟩ "/none" == .error .cannotChangeOnline
#guard ["/none", "/in", "/in/notes.txt", "/in/contract.rgb"].all fun p =>
  provided bob2 bobO p == .error (.invalidFilePath p)
-- a transfer out of the bounds of its types does not load
#guard provided bob2 bobO "/in/unbounded.rgb" == .error (.invalidFilePath "/in/unbounded.rgb")
-- the file is loaded before any receive is matched
#guard provided bob1 bobO "/in/notes.txt" == .error (.invalidFilePath "/in/notes.txt")
#guard provided bob1 bobO "/in/transfer.rgb" matches .error (.cannotProvideOutOfBandConsignment _)

/-! ## A wallet's fascia inspection -/

/-- The fascia of Alice's send to Bob, in a file, and the PSBT of its transaction. -/
def sendFascia : Fascia := (opOf begun.1 begun.2.txid).fascia.getD default
def fasciaFile (f : Fascia) : NoWallet.FasciaFile := .file 2000 (some f) false
/-- `w`'s inspection of the PSBT of `tx` on `c` with the fascia `f` its transaction replaces. -/
def inspectAs (w : Wallet) (c : Chain) (tx : Tx) (f : Fascia := sendFascia)
    (psbt : Option Psbt := none) : Result NoWallet.RgbInspection :=
  w.inspectFascia (.ok (psbt.getD (Psbt.ofTx c tx))) "op.fascia"
    (fasciaFile { f with sealWitness.tx := tx }) none 4096 4
/-- Inputs and outputs of each transition: opout index, input, assignment; concealed, ours. -/
def seen (r : Result NoWallet.RgbInspection) :=
  r.map fun i => i.operations.map fun o => o.transitions.map fun t =>
    (t.inputs.map fun x => (x.opout.index, x.vin, x.assignment),
     t.outputs.map fun x => (x.isConcealed, x.isOurs))
-- the stash resolves both inputs; Alice owns the change, sorted first by its revealed seal, not
-- Bob's concealed seal
#guard seen (inspectAs alice5 world2.chain begun.2.psbt.tx)
  == .ok [[([(0, some 1, some (.fungible 600)), (1, some 0, some (.fungible 400))],
      [(false, some true), (true, some false)])]]
-- Bob's concealed seal shows his invoice's recipient id, on the network of the contract's genesis;
-- a stash that knows the concealed seal owns it
#guard (inspectAs alice5 world2.chain begun.2.psbt.tx).map (fun i => i.operations.flatMap
    (·.transitions.flatMap (·.outputs.filterMap (·.recipientId)))) == .ok [invoice.recipientId]
/-- Alice with the stash's record of Bob's concealed seal. -/
def knowsBob : Wallet :=
  { alice5 with stock := { alice5.stock with
    secretSeals := alice5.stock.secretSeals ++ bob2.stock.secretSeals } }
#guard seen (inspectAs knowsBob world2.chain begun.2.psbt.tx)
  == .ok [[([(0, some 1, some (.fungible 600)), (1, some 0, some (.fungible 400))],
      [(false, some true), (true, some true)])]]
-- without a wallet the same fascia resolves no input and tells no owner
#guard seen (NoWallet.inspectFascia (.ok begun.2.psbt) "op.fascia" (fasciaFile sendFascia) none
    4096 4 .regtest)
  == .ok [[([(0, none, none), (1, none, none)], [(false, none), (true, none)])]]
-- every input must carry the output it spends, and be the wallet's
#guard (inspectAs alice5 world2.chain begun.2.psbt.tx
    (psbt := some { Psbt.ofTx world2.chain begun.2.psbt.tx with inputs := [{}, {}] })).map (·.txid)
  == .error (.rgbInspection "RGB-related PSBTs require segwit")
#guard (inspectAs bob2 world2.chain begun.2.psbt.tx).map (·.txid)
  == .error (.rgbInspection "found a PSBT input that does not belong to this wallet")
-- a transaction spending other UTXOs of the wallet leaves the bundle's inputs unknown
def unallocated : List Outpoint :=
  ((alice5.listUnspents).filter (·.rgbAllocations.isEmpty)).map (·.utxo.outpoint)
def otherInputs : Tx :=
  { begun.2.psbt.tx with inputs := (unallocated.take 2).map (⟨·, 0xFFFFFFFD⟩) }
def usdtCid : ContractId := (alice5.contractIdOf? usdt).getD default
/-- The first input of the send's transition. -/
def firstInput : Opout :=
  ((sendFascia.bundles.find? usdtCid).bind fun b => b.knownTransitions.head?.bind fun kt =>
    kt.transition.inputs.toList.head?).getD default
#guard (inspectAs alice5 world2.chain otherInputs).map (·.txid)
  == .error (.rgbInspection s!"bundle for contract {usdtCid}: unknown input {firstInput}")
-- a wallet whose stash lacks the bundle's contract cannot inspect it
def bobInputs : Tx :=
  let ins := (bob1.listUnspents.take 2).map fun u => (⟨u.utxo.outpoint, 0xFFFFFFFD⟩ : TxIn)
  { begun.2.psbt.tx with inputs := ins }
#guard (inspectAs bob1 world2.chain bobInputs).map (·.txid)
  == .error (.internal s!"genesis {usdtCid} not found")
-- a spent output whose allocation the bundle does not spend is refused: it would be lost
def burnTx : Tx := IfaOperations.burnBegun.2.psbt.tx
def linkUtxo : Outpoint := ((IfaOperations.burnBegun.1.listUnspents.find? fun u =>
  u.rgbAllocations.any (·.assignment == .linkRight)).map (·.utxo.outpoint)).getD default
def burnPlusLink : Tx := { burnTx with inputs := burnTx.inputs ++ [⟨linkUtxo, 0xFFFFFFFD⟩] }
def infCid : ContractId := (IfaOperations.burnBegun.1.contractIdOf? IfaOperations.inf).getD default
-- a burn's outputs, on its witness output and on a UTXO the DB knows, are both the wallet's
#guard seen (inspectAs IfaOperations.burnBegun.1 IfaOperations.w1.chain burnTx
    ((begunOp IfaOperations.burnBegun).fascia.getD default))
  == .ok [[([(0, some 1, some (.fungible 100)), (0, some 0, some (.fungible 30))],
      [(false, some true), (false, some true)]), ([(1, some 0, some (.fungible 40))], [])]]
#guard (inspectAs IfaOperations.burnBegun.1 IfaOperations.w1.chain burnPlusLink
    ((begunOp IfaOperations.burnBegun).fascia.getD default)).map (·.txid)
  == .error (.rgbInspection (s!"bundle for contract {infCid}: stock contains 1 input(s) not " ++
    s!"declared in bundle (malformed transfer?): {(IfaOperations.burnBegun.1.stock.allocationsAt
      infCid [linkUtxo]).map (·.2.1.debugText)}"))
-- with a P2TR output after the OP_RETURN one the commitment stays; before it, the opret proof
-- does not verify (the with-wallet half of rgb-lib's ignored-commitment test)
def withP2tr (i : Nat) : Tx :=
  let o : TxOut := ⟨1000, bob1.coloredScript 3⟩
  let outs := begun.2.psbt.tx.outputs
  { begun.2.psbt.tx with outputs := outs.take i ++ o :: outs.drop i }
#guard begun.2.psbt.tx.outputs.map (·.script.isOpReturn) == [true, false]
#guard (inspectAs alice5 world2.chain (withP2tr 2)) matches .ok _
#guard (inspectAs alice5 world2.chain (withP2tr 0)).map (·.txid) == .error (.rgbInspection
  (s!"witness {(withP2tr 0).txid} doesn't commit to " ++
    s!"{sendFascia.sealWitness.mpcBlock.commitment}: first taproot or OP_RETURN output of the " ++
    "transaction can only host a tapret1st commitment, which doesn't match the method of the " ++
    "proof."))

/-! ## The schema rule of an inspection -/

/-- The assignments of one output of type `ty` holding `ta`, as `outputs_info` reads them. -/
def outputsOf (schema : Option AssetSchema) (ty : AssignmentType) (ta : TypedAssigns GraphSeal) :
    Except Error (List Assignment) :=
  (NoWallet.outputsInfo "ctx" schema (OrdMap.ofList [(ty, ta)]) .bitcoinRegtest none none).map
    (·.map (·.assignment))
/-- A declarative output. -/
def void : TypedAssigns GraphSeal := .declarative [.revealed (GraphSeal.witnessVout 0 0)]
-- a schema's own types show; one it does not define is unknown, one it defines with state
-- rgb-lib does not show for it is unsupported; without a schema any type rgb-lib shows passes
#guard outputsOf (some .ifa) Schemas.osLink void == .ok [.linkRight] &&
  outputsOf (some .bfa) Schemas.osMint void == .ok [.mintRight]
#guard outputsOf (some .nia) Schemas.osLink void ==
  .error (.rgbInspection "ctx: unknown assignment type: 4012")
#guard outputsOf (some .nia) Schemas.osAsset
    (.structured [(.revealed (GraphSeal.witnessVout 0 0), default)]) ==
  .error (.rgbInspection "ctx: currently unsupported assignment type: 4000")
#guard outputsOf none Schemas.osLink void == .ok [.linkRight] &&
  outputsOf none ⟨65535⟩ void == .error (.rgbInspection "ctx: unknown assignment type: 65535")
/-- Alice's send with its transition also assigning a link right, committed again. -/
def linkedSend : Fascia :=
  let b := (sendFascia.bundles.find? usdtCid).getD default
  let t := (b.knownTransitions.head?.map (·.transition)).getD default
  let t' := { t with assignments := t.assignments.insert Schemas.osLink void }
  let tx := begun.2.psbt.tx
  let bare := { tx with outputs := tx.outputs.map fun o =>
    if o.script.isOpReturn then ⟨0, .opReturn none⟩ else o }
  (commitBundles bare [(usdtCid, TransitionBundle.ofTransitions [t'])] 5).toOption.getD default
-- a wallet reads the asset's schema from its genesis: NIA has no link right; without a wallet
-- the link right shows
#guard (inspectAs alice5 world2.chain linkedSend.sealWitness.tx linkedSend).map (·.txid) ==
  .error (.rgbInspection s!"bundle for contract {usdtCid}: unknown assignment type: 4012")
#guard (NoWallet.inspectFascia (.ok (Psbt.ofTx world2.chain linkedSend.sealWitness.tx))
    "op.fascia" (fasciaFile linkedSend) none 4096 4 .regtest).map (fun i =>
      i.operations.flatMap (·.transitions.flatMap (·.outputs.map (·.assignment))))
  == .ok [.fungible 400, .fungible 600, .linkRight]

-- fee estimation from Esplora's map: exact targets, interpolation, bounds
def estimates : FeeEstimates := .esplora [(1, 20), (6, 10), (144, 2)]
#guard Wallet.feeEstimation estimates 6 == .ok 10
#guard Wallet.feeEstimation estimates 3 == .ok 16
#guard Wallet.feeEstimation estimates 0 == .error .invalidEstimationBlocks
#guard Wallet.feeEstimation estimates 1009 == .error .invalidEstimationBlocks
#guard Wallet.feeEstimation (.esplora []) 6 == .error .cannotEstimateFees
#guard Wallet.feeEstimation estimates 500 == .error (.internal "esplora map doesn't contain the expected keys")
-- the interpolation is not rounded, either way; estimates are fractional sat/vB
#guard Wallet.feeEstimation (.esplora [(1, 20), (6, 11)]) 3 == .ok 16.4
#guard Wallet.feeEstimation (.esplora [(1, 10), (6, 11)]) 3 == .ok 10.4
#guard Wallet.feeEstimation (.esplora [(1, 1.5), (6, 2.5)]) 6 == .ok 2.5
-- Electrum's BTC/kB and Bitcoin Core's sat/kvB in sat/vB; no estimate is an error
#guard Wallet.feeEstimation (.electrum 0.00012345) 3 == .ok 12.345 &&
  Wallet.feeEstimation (.electrum (-1)) 3 == .error .cannotEstimateFees
#guard Wallet.feeEstimation (.bitcoind (some 1500)) 3 == .ok 1.5 &&
  Wallet.feeEstimation (.bitcoind none) 3 == .error .cannotEstimateFees
-- the target is checked first, whatever the indexer
#guard Wallet.feeEstimation (.bitcoind none) 0 == .error .invalidEstimationBlocks
-- it needs the wallet's session first
/-- Alice's Electrum server estimating 0.00016 BTC/kB within 3 blocks. -/
def wEst : World :=
  world2.withIndexer defaultIndexerUrl ⟨.electrum true [(3, 0.00016)], .bitcoinRegtest, false⟩
#guard alice5.getFeeEstimation wEst aliceO 3 == .ok 16
#guard bob0.getFeeEstimation wEst aliceO 0 == .error .offline
#guard alice5.getFeeEstimation wEst ⟨0⟩ 3 == .error .cannotChangeOnline

-- importing a contract makes a backup required
#guard (bob1.importContract { exportedTo.1 with now := world2.now + 9 } exportPath).map
  (·.1.db.backupInfo.lastOperationTimestamp) == .ok (world2.now + 9)
-- BDK finalizes a PSBT when every input is final, so one with no input
#guard alice5.finalizePsbt (.ok { tx := mkTx [] [], inputs := [] }) ==
  .ok { tx := mkTx [] [], inputs := [] }

/-! ## An IFA asset imported or received -/

/-- Alice's IFA asset: 100 issued, 50 more allowed, a reject list. -/
def ifaIssued : Wallet × AssetIFA :=
  (alice5.issueAssetIfa world2.now "INF" "Inflatable" 0 [100] [50]
    (rejectListUrl := some "https://rl.test")).toOption.get!
def ifaId : String := ifaIssued.2.assetId
/-- The world with the asset's reject list served, empty. -/
def worldRl : World := world2.withRejectList "https://rl.test" ""
def inflatedIfa : Wallet × World × OperationResult :=
  (ifaIssued.1.inflate worldRl aliceO ifaId [30]).toOption.get!
def wInf : World := { inflatedIfa.2.1 with chain := inflatedIfa.2.1.chain.mine }
/-- Alice after the inflation of 30 settled, then issuing an asset linked from hers. -/
def aliceInf : Wallet × AssetIFA :=
  ((inflatedIfa.1.refresh wInf aliceO).toOption.get!.1.issueAssetIfa wInf.now "KID" "Child" 0 [5] []
    (linkedFrom := some ifaId)).toOption.get!
/-- The genesis-only consignment of an asset of Alice's. -/
def contractOf (id : String) : Consignment := (aliceInf.1.contractConsignment id).toOption.get!
def bobIfa : Wallet :=
  (((((bob1.importLoadedContract world2.now (contractOf ifaId)).exec {}).1.toOption.get!
    ).importLoadedContract world2.now (contractOf aliceInf.2.assetId)).exec {}).1.toOption.get!
-- imported, the asset shows its max supply, its initial supply as circulating, its reject list
#guard ((bobIfa.listAssets [.ifa]).ifa.map (·.map fun a =>
    (a.maxSupply, a.knownCirculatingSupply, a.rejectList)))
  == some [(150, 100, some (.url "https://rl.test")), (5, 5, none)]
-- the linked one shows the contract it was issued linked from
#guard (bobIfa.getAssetMetadata aliceInf.2.assetId).map (·.linkedFromContract) == .ok (some ifaId)
/-- `w`'s receive of the 130 Alice holds, sent and handed over out of band: the receiver's wallet,
the world, the receive and the sender's wallet. -/
def got130 (w : Wallet) : Wallet × World × ReceiveData × Wallet :=
  let r := received (w.blindReceive wInf none (.fungible 130) (wInf.now + 86400))
  let to : Recipient := { recipientId := r.2.recipientId, assignment := .fungible 130 }
  let b :=
    (aliceInf.1.sendBegin wInf aliceO [(ifaId, [to])] false 1 1 (wInf.now + 3600)).toOption.get!
  let e := (b.1.sendEnd wInf aliceO (b.1.signed b.2.psbt)).toOption.get!
  let g := (r.1.provideOutOfBandConsignment (handOver e.2.1 (sentOf e)) bobO oobPath).toOption.get!
  (g.1, e.2.1, r.2, e.1)
/-- The known circulating supply of the asset in a wallet. -/
def knownSupply (w : Wallet) : Option Nat := (w.db.asset? ifaId).bind (·.knownCirculatingSupply)
-- received for the first time, it is known from the consignment that 130 were issued
#guard knownSupply (got130 bob1).1 == some 130
def bobGot130 : Wallet × World × ReceiveData × Wallet := got130 bobIfa
-- imported before, 100 are known until the transfer with the inflation in its history settles
#guard knownSupply bobGot130.1 == some 100
def bobSettled130 : Wallet :=
  let acked := (bobGot130.2.2.2.provideOutOfBandAck bobGot130.2.1 aliceO
    bobGot130.2.2.1.recipientId).toOption.get!
  (bobGot130.1.refresh { acked.2.1 with chain := acked.2.1.chain.mine } bobO).toOption.get!.1
-- then 130
#guard knownSupply bobSettled130 == some 130 &&
  bobSettled130.assetBalance ifaId == .ok ⟨130, 130, 130⟩

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

-- a builder error is an internal error with its Display text
#guard (Wallet.built (α := Unit) (.error (.error (.confinement 65536 65535)))) == .error
  (.internal "operation results in collection size 65536 exceeding 65535, which is prohibited")

end Rgb.Examples.ContractsScenario
