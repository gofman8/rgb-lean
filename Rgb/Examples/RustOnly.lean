import Rgb.Lib.RustOnly
import Rgb.Examples.Media
import Rgb.Examples.RejectListWallet

/-!
# The Rust-only API

What an RGB Lightning node does with rgb-lib's Rust-only methods: Alice colors a PSBT she built
(its taproot output puts the `OP_RETURN` first and shifts the vouts), consumes it and hands the
consignment to Bob, who accepts it off-chain and saves the asset; the fascia of a commitment kept
as ignored, archived and restored by hand, then forced through `update_witnesses`; the heights of
transactions; a donation whose consignments `create_consignments` writes and whose end only
updates the database; and the wallet data calls, with every error path.
-/

namespace Rgb.Examples.RustOnlyScenario

open Rgb Rgb.Lib Rgb.Lib.RustOnly
open WalletScenario (usdt alice3 statusOf opOf)
open TransferScenario (alice5 aliceO bob0 bob1 bobO world2 toBob)
open MediaScenario (cfaM udaM mediaOf fileTxt qrPng)
open ProxyTransferScenario (wp url)

/-! ## Coloring a PSBT -/

def cid : ContractId := (alice5.contractIdOf? usdt).get!
/-- Alice's UTXO holding her 600 USDT. -/
def o600 : Outpoint := ((alice5.stock.allocations cid).find? (·.2.2 == .amount 600)).get!.1
/-- Bob's taproot script. -/
def bobScript : Script := bob1.coloredScript 0
/-- Alice's PSBT spending the 600: 500 sats to Bob, the rest the fee. -/
def psbt0 : Psbt := alice5.psbtOf (mkTx [o600] [⟨500, bobScript⟩])
/-- Coloring one contract `c` with the output map `m`, the same static blinding for the seals and
the MPC entropy. -/
def info (blinding : Option UInt64 := some 777) (m : List (UInt32 × UInt64) := [(0, 600)])
    (c : ContractId := cid) (nonce : Option UInt64 := none) : ColoringInfo :=
  { assetInfoMap :=
      OrdMap.ofList [(c, { outputMap := OrdMap.ofList m, staticBlinding := blinding })]
    staticBlinding := blinding, nonce }
def colored : Psbt × Fascia × AssetBeneficiariesMap := (colorPsbt alice5 psbt0 info).toOption.get!
def fascia : Fascia := colored.2.1
def txidC : Txid := colored.1.tx.txid
/-- The transitions of a fascia's bundles. -/
def transitionsOf (f : Fascia) : List Transition :=
  f.bundles.toList.flatMap fun (_, b) => b.knownTransitions.map (·.transition)
/-- Bob's seal: output 1, after the `OP_RETURN`. -/
def bobSeal : BuilderSeal GraphSeal := .revealed (GraphSeal.witnessVout 1 777)

-- Bob's output is taproot: the `OP_RETURN` goes first and carries the commitment; the PSBT is made
-- again from its transaction, its input data dropped
#guard colored.1.tx.outputs.map (·.script.isOpReturn) == [true, false]
#guard (colored.1.tx.outputs.head?.map (·.script)) matches some (Script.opReturn (some _))
#guard colored.1.inputs == [default] && colored.1.tx.inputs == psbt0.tx.inputs
-- one transition spending the 600, which vout 0 of the map takes at vout 1, with the blinding;
-- the static blinding is the MPC entropy; the fascia's witness is the PSBT's transaction
#guard (transitionsOf fascia).map (fun t => (t.inputs.toList.length, t.assignments.toList)) ==
  [(1, [(Schemas.osAsset, .fungible [(bobSeal, ⟨600⟩)])])]
#guard (transitionsOf fascia).map (·.nonce) == [0xFFFFFFFFFFFFFFFF]
#guard fascia.sealWitness.mpcBlock.entropy == some 777 && fascia.witnessId == txidC
#guard colored.2.2 == [(cid, [bobSeal])]
-- without static blindings the entropy argument stands for rgb-lib's random draws
#guard (colorPsbt alice5 psbt0 (info none) 5).map (fun (_, f, b) =>
    (f.sealWitness.mpcBlock.entropy, b)) ==
  .ok (some 5, [(cid, [.revealed (GraphSeal.witnessVout 1 6)])])

/-! ### A UDA, outputs without taproot, a nonce -/

def udaIssued : Wallet × AssetUDA :=
  ((alice5.issueAssetUda world2.now "NFT" "Unique" none 0).exec {}).1.toOption.get!
def aliceU : Wallet := udaIssued.1
def udaCid : ContractId := (aliceU.contractIdOf? udaIssued.2.assetId).get!
def oUda : Outpoint := ((aliceU.stock.allocations udaCid).headD default).1
/-- All of the UTXO to a P2WPKH script. -/
def psbtU : Psbt := aliceU.psbtOf (mkTx [oUda] [⟨500, .p2wpkh "bob"⟩])
def coloredU : Psbt × Fascia × AssetBeneficiariesMap :=
  (colorPsbt aliceU psbtU (info none [(0, 1)] udaCid (some 42))).toOption.get!
-- no taproot output: the `OP_RETURN` is appended and vout 0 stays; the transition carries the
-- nonce and moves the token's data
#guard coloredU.1.tx.outputs.map (·.script.isOpReturn) == [false, true]
#guard coloredU.2.2 == [(udaCid, [.revealed (GraphSeal.witnessVout 0 1)])]
#guard (transitionsOf coloredU.2.1).map (fun t => (t.nonce, t.assignments.toList.map (·.1))) ==
  [(42, [Schemas.osAsset])]
#guard (transitionsOf coloredU.2.1).map (fun t => t.assignments.toList.map fun (_, ta) =>
    ta.items.map fun (bs, st) => (bs, AllocatedState.ofRevealed st)) ==
  [[[(.revealed (GraphSeal.witnessVout 0 1),
    ((aliceU.stock.allocations udaCid).headD default).2.2)]]]

/-! ### Refusals, in rgb-lib's order -/

/-- The error of coloring `psbt0` (or `p`) for Alice. -/
def colorErr (i : ColoringInfo) (p : Psbt := psbt0) (w : Wallet := alice5) : Option Error :=
  match colorPsbt w p i with
  | .ok _ => none
  | .error e => some e
def fakeCid : ContractId := ⟨Digest.of "fake" []⟩

-- a contract the stash does not hold
#guard colorErr (info (c := fakeCid)) == some (.assetNotFound (toString fakeCid))
-- a vout past the outputs, once shifted; one equal to their count passes
#guard colorErr (info (m := [(666, 600)])) ==
  some (.invalidColoringInfo "invalid vout in output_map, does not exist in the given PSBT")
#guard colorErr (info (m := [(1, 600)])) == none
-- more than the inputs hold
#guard colorErr (info (m := [(0, 999)])) ==
  some (.invalidColoringInfo "total amount in output_map (999) greater than available (600)")
-- sums past `u64::MAX` and a vout past `u32::MAX` once shifted
#guard colorErr (info (m := [(0, 0xFFFFFFFFFFFFFFFF), (1, 1)])) ==
  some (.invalidColoringInfo "total amount in output_map exceeds u64::MAX")
#guard colorErr (info (m := [(0xFFFFFFFF, 600)])) ==
  some (.invalidColoringInfo "vout in output_map is too large")
/-- Alice with a second allocation of the contract on the 600's UTXO, of `u64::MAX`. -/
def aliceHuge : Wallet :=
  let row := ((alice5.stock.allocs.find? (·.state == .amount 600)).get!)
  let big := { row with opout := { row.opout with no := 9 }, state := .amount 0xFFFFFFFFFFFFFFFF }
  { alice5 with stock := { alice5.stock with allocs := alice5.stock.allocs ++ [big] } }
#guard colorErr info (w := aliceHuge) ==
  some (.invalidColoringInfo "total asset amount in inputs exceeds u64::MAX")
-- amounts of zero are skipped
#guard (colorPsbt alice5 psbt0 (info (m := [(0, 600), (1, 0)]))).map (·.2.2) == .ok colored.2.2
-- the UDA's state is not on the inputs: its unwrap panics, before the amounts are compared
#guard colorErr (info none [(0, 1)] udaCid) (w := aliceU) == some (.internal unwrapNone)
-- nothing to spend and nothing to assign: the transition without inputs panics
#guard colorErr (info none [] udaCid) (w := aliceU) == some
  (.internal "collection size mismatch, use try_from instead: Undersize { len: 0, min_len: 1 }")
-- no contract: no commitment
#guard colorErr { assetInfoMap := {} } matches some (.internal _)
-- the colored PSBT must parse back: with 100 000 outputs its global map passes `MAX_VEC_SIZE`
#guard colorErr info (alice5.psbtOf (mkTx [o600] (List.replicate 100000 ⟨0, bobScript⟩))) ==
  some (.internal "PSBT can't be parsed back: bitcoin consensus encoding error")
-- the transaction must extract: outputs above the inputs
#guard colorErr info (alice5.psbtOf (mkTx [o600] [⟨5000, bobScript⟩])) ==
  some (.internal ("Error from bdk extracting TX: Transaction would be invalid due to output " ++
    "value being greater than input value."))
-- inputs without their values are fine (a commitment transaction's PSBT)
#guard (colorPsbt alice5 { psbt0 with inputs := [default] } info).map (·.2.1) == .ok fascia
-- a finalized PSBT without `OP_RETURN` cannot be made again from its transaction
def finalized : Psbt :=
  { psbt0 with inputs := psbt0.inputs.map fun i =>
      { i with
        finalWitness := some { script := alice5.coloredScript 0, msg := default, ty := 0 } } }
#guard colorErr info finalized == some (.internal unsignedTxHasWitnesses)
-- an `OP_RETURN` already there stays, with the input data, and the vouts still shift when an
-- output is taproot: vout 0 lands on the `OP_RETURN`
def withOpret : Psbt := alice5.psbtOf (mkTx [o600] [⟨500, bobScript⟩, ⟨0, .opReturn none⟩])
#guard (colorPsbt alice5 withOpret info).map (fun (p, _, b) =>
    (p.inputs == withOpret.inputs, p.tx.outputs.map (·.script.isOpReturn), b)) ==
  .ok (true, [false, true], [(cid, [bobSeal])])
-- RGB data the PSBT carries: dropped with a PSBT made again, else the coloring starts from it
/-- RGB data of `p`: MPC entropy `e` on output `i`, then the transitions `ts`. -/
def carrying (p : Psbt) (i : Nat) (e : UInt64) (ts : List Transition := []) : RgbPsbt :=
  match ((({ tx := p.tx } : RgbPsbt).setMpcEntropy i e).toOption.map (·.1)).bind fun r =>
      ((r.pushTransitions ts).toOption.map (·.1)) with
  | some r => r
  | none => { tx := p.tx }
def coloredOpret : Result Fascia := (colorPsbt alice5 withOpret info).map (·.2.1)
#guard (colorPsbt alice5 psbt0 info (rgbData := some (carrying psbt0 0 5))).map (·.2.1)
  == .ok fascia
-- an entropy on the host other than the static blinding; the same one
#guard (colorPsbt alice5 withOpret info (rgbData := some (carrying withOpret 1 5))).map (·.2.1) ==
  .error (.internal "RGB PSBT error: the key contains invalid value.")
#guard (colorPsbt alice5 withOpret info (rgbData := some (carrying withOpret 1 777))).map (·.2.1)
  == coloredOpret
-- the transition the coloring makes, carried already; one spending its input otherwise
#guard (colorPsbt alice5 withOpret info
    (rgbData := some (carrying withOpret 1 777 (transitionsOf fascia)))).map (·.2.1) == coloredOpret
#guard (colorPsbt alice5 withOpret (info (m := [(0, 500)]))
    (rgbData := some (carrying withOpret 1 777 (transitionsOf fascia)))).map (·.2.1) ==
  .error (.internal
    "RGB PSBT error: the opout is already signalled as spent by a different opid")
-- a host output that carries an opret commitment already: the commit fails
#guard (colorPsbt alice5 withOpret info (rgbData := some ((carrying withOpret 1 777).updateOutput 1
    fun o => { o with opretCommitment := some (Digest.of "c" []) }))).map (·.2.1) ==
  .error (.internal ("Error creating RGB commitment: output already contains commitment; " ++
    "there must be a single commitment per output."))
-- a failed coloring keeps what it did to the caller's PSBT
/-- The result of coloring `p` carrying `r` for Alice, and the PSBT and RGB data it leaves. -/
def colorLeft (i : ColoringInfo) (p : Psbt := psbt0) (r : Option RgbPsbt := none) :
    Result (Fascia × AssetBeneficiariesMap) × Psbt × Option RgbPsbt :=
  ((colorPsbtStep alice5 i).run).run (p, r)
-- made again with its `OP_RETURN`, its input data and RGB data dropped
#guard let (r, p, d) := colorLeft (info (m := [(666, 600)])) psbt0 (some (carrying psbt0 0 777))
  r.isOk == false && p != psbt0 && p.tx.outputs.map (·.script.isOpReturn) == [true, false] &&
    p.inputs == [default] && d.isNone
-- its `OP_RETURN` flagged as the opret host when the entropy it carries is another
#guard let (r, p, d) := colorLeft info withOpret (some (carrying withOpret 1 5))
  r.map (·.2) == .error (.internal "RGB PSBT error: the key contains invalid value.") &&
    p == withOpret && d.map (fun x => ((x.output 1).opretHost, (x.output 1).mpcEntropy)) ==
      some (true, (carrying withOpret 1 5).output 1 |>.mpcEntropy)
-- the transition pushed, the close method set and the MPC commitment made when the opret
-- commitment fails
#guard let (r, _, d) := colorLeft info withOpret (some ((carrying withOpret 1 777).updateOutput 1
    fun o => { o with opretCommitment := some (Digest.of "c" []) }))
  r.isOk == false && d.map (·.transitions.size) == some 1 &&
    d.map (·.closeMethod.isSome) == some true &&
    d.map (·.output 1 |>.mpcCommitment.isSome) == some true
-- `color_psbt_and_consume` colors the RGB data the PSBT carries too
#guard (colorPsbtAndConsume alice5 world2 withOpret info
    (rgbData := some (carrying withOpret 1 5))).map (·.2.2.length) ==
  .error (.internal "RGB PSBT error: the key contains invalid value.")

/-! ## Consuming, and the consignment for Bob -/

def consumed : Wallet × Psbt × List Consignment :=
  (colorPsbtAndConsume alice5 world2 psbt0 info).toOption.get!
def consignment : Consignment := consumed.2.2.headD default

-- the same PSBT as `color_psbt`; Alice's stash takes the transfer as tentative
#guard consumed.2.1 == colored.1
#guard consumed.1.stock.ord? txidC == some .tentative
#guard (consumed.1.stock.allocationsAt cid [⟨txidC, 1⟩]).map (·.2.2) == [.amount 600]
-- one consignment per contract, under the witness
#guard consumed.2.2.map (fun c => (c.transfer, c.contractId, c.bundles.map (·.witnessId))) ==
  [(true, cid, [txidC])]
-- a failing coloring changes nothing
#guard (colorPsbtAndConsume alice5 world2 psbt0 (info (c := fakeCid))).map (·.2.2.length) ==
  .error (.assetNotFound (toString fakeCid))

/-! ## Bob accepts it off-chain -/

/-- Where the node keeps the consignment. -/
def cPath : String := "/rln/consignment_out.rgb"
def worldC : World := { world2 with fs := world2.fs.write cPath (.rgb (consignment.save true) 1) }
/-- Bob's acceptance of the file at `path` paying `vout`, from wallet `w`. -/
def accept (w : Wallet := bob1) (world : World := worldC) (path : String := cPath)
    (txid : String := toString txidC) (vout : UInt32 := 1) (blinding : UInt64 := 777) :=
  acceptTransferConsignment w world bobO path txid vout blinding
def bob2 : Wallet := (accept).toOption.get!.1

-- the consignment, what it pays the vout, and no media
#guard (accept).map (fun (_, c, a, d) => (c == consignment, a, d)) ==
  .ok (true, [.fungible 600], [])
-- Bob's stash has the transfer, its witness tentative; no asset row is saved
#guard (bob2.stock.allocationsAt cid [⟨txidC, 1⟩]).map (·.2.2) == [.amount 600]
#guard bob2.stock.ord? txidC == some .tentative && !isAssetKnown bob2 cid
-- a vout the consignment does not pay: accepted, nothing received; the blinding is not compared
#guard (accept (vout := 0)).map (·.2.2.1) == .ok []
#guard (accept (blinding := 1)).map (·.2.2.1) == .ok [.fungible 600]
-- refusals: offline, the txid, the file, the schema, its support, the validation
#guard (acceptTransferConsignment bob0 worldC ⟨0⟩ cPath "x" 1 777).map (·.2.2.1) == .error .offline
#guard (accept (txid := "invalidTxid")).map (·.2.2.1) == .error .invalidTxid
#guard (accept (path := "invalidConsignmentPath")).map (·.2.2.1) ==
  .error (.invalidFilePath "invalidConsignmentPath")
def worldK : World := { worldC with fs := worldC.fs.write cPath (.rgb (consignment.save false) 1) }
#guard (accept (world := worldK)).map (·.2.2.1) == .error (.invalidFilePath cPath)
def unknownSchema : Consignment :=
  { consignment with genesis := { consignment.genesis with schemaId := ⟨Digest.of "x" []⟩ } }
def worldS : World := { worldC with fs := worldC.fs.write cPath (.rgb (unknownSchema.save true) 1) }
#guard (accept (world := worldS)).map (·.2.2.1) ==
  .error (.unknownRgbSchema (toString unknownSchema.schemaId))
#guard (accept { bob1 with data := { bob1.data with supportedSchemas := [.cfa] } }).map
    (·.2.2.1) == .error (.unsupportedSchema .nia)
/-- The consignment with its witness transaction paying Bob 400 sats more. -/
def tampered : Consignment :=
  { consignment with bundles := consignment.bundles.map fun wb =>
      { wb with tx := { wb.tx with outputs := wb.tx.outputs ++ [⟨400, bobScript⟩] } } }
def worldT : World := { worldC with fs := worldC.fs.write cPath (.rgb (tampered.save true) 1) }
#guard (accept (world := worldT)).map (·.2.2.1) == .error .invalidConsignment

/-! ## Bob saves the asset -/

def bobSaved : Result Wallet := saveNewAsset bob1 worldC bobO consignment (toString txidC)
#guard bobSaved.map (isAssetKnown · cid) == .ok true
#guard bobSaved.map (fun w => (w.db.asset? usdt).map fun a => (a.name, a.schema, a.precision)) ==
  .ok (some ("Tether", .nia, 2))
-- a known asset breaks the unique index of asset ids
#guard (bobSaved >>= fun w => saveNewAsset w worldC bobO consignment (toString txidC)).map
    (isAssetKnown · cid) == .error (.database assetIdTaken)
-- the witness must come from the consignment: by another txid it is looked for on chain, and the
-- validation error is reported as it is
#guard (saveNewAsset bob1 worldC bobO consignment "00000000").map (isAssetKnown · cid) matches
  .error (.consignmentValidationFailed _)
#guard (saveNewAsset bob0 worldC ⟨0⟩ consignment "x").map (isAssetKnown · cid) == .error .offline
#guard (saveNewAsset bob1 worldC bobO consignment "invalidTxid").map (isAssetKnown · cid) ==
  .error .invalidTxid
#guard (saveNewAsset bob1 worldC bobO unknownSchema (toString txidC)).map (isAssetKnown · cid) ==
  .error (.unknownRgbSchema (toString unknownSchema.schemaId))
/-- Bob's wallet made without NIA among its schemas, whose stash has no NIA schema. -/
def bobNoNia : Wallet :=
  let schemas := bob1.stock.schemas.filter (·.schema.schemaId != consignment.schemaId)
  { bob1 with data := { bob1.data with supportedSchemas := [.cfa] }
              stock := { bob1.stock with schemas } }
-- the stash refuses a contract of a schema it lacks, with `StockError`'s text of the schema id
#guard (saveNewAsset bobNoNia worldC bobO consignment (toString txidC)).map (isAssetKnown · cid) ==
  .error (.internal s!"Stock err: {consignment.schemaId}")

/-! ## Off-chain witnesses -/

/-- The fascia consumed as tentative (no status given), and as an off-chain commitment. -/
def aliceF : Wallet := (consumeFascia alice5 fascia none).toOption.get!
def aliceI : Wallet := (consumeFascia alice5 fascia (some .ignored)).toOption.get!
/-- Alice's allocations on Bob's output of the colored transaction. -/
def atBob (w : Wallet) : List AllocatedState := (w.stock.allocationsAt cid [⟨txidC, 1⟩]).map (·.2.2)

#guard aliceF.stock.ord? txidC == some .tentative && atBob aliceF == [.amount 600]
-- an ignored witness takes part in the state
#guard aliceI.stock.ord? txidC == some .ignored && atBob aliceI == [.amount 600]
-- a stash without the contract refuses the fascia
#guard (consumeFascia bob1 fascia none).map (·.stock.ord? txidC) ==
  .error (Wallet.stockError (.inconsistency (.contractAbsent cid)))
#guard Wallet.stockError (.inconsistency (.contractAbsent cid)) == .internal
  (s!"Stock err: contract {cid} is unknown. Probably you haven't imported the contract yet.\n" ++
    "It may happen due to an RGB ops library bug, or indicate internal inconsistency and " ++
    "compromised data storage.")
-- archived by hand, the transfer's state goes; tentative again, it comes back (RBF)
def aliceA : Wallet := upsertWitness aliceI txidC .archived
#guard atBob aliceA == [] && atBob (upsertWitness aliceA txidC .tentative) == [.amount 600]
-- archiving a settled receive's witness leaves its database rows: the wallet invariants hold
#guard (upsertWitness TransferScenario.bobDone.1 TransferScenario.begun.2.txid .archived).broken
  == []
-- a witness the stash does not know gets a status as well
#guard (upsertWitness alice5 txidC .tentative).stock.ord? txidC == some .tentative

/-! ### Resolved again -/

/-- The colored transaction, signed by its owners, in the mempool; then mined. -/
def worldM : World :=
  { world2 with
    chain := (world2.chain.broadcast (world2.chain.ownerSigned colored.1.tx)).toOption.get! }
def worldB : World := { worldM with chain := worldM.chain.mine }

-- an ignored witness is not asked about unless forced; unbroadcast, it is then archived
#guard (updateWitnesses aliceI world2 aliceO 0 []).map (·.2) == .ok ⟨0, []⟩
#guard (updateWitnesses aliceI world2 aliceO 0 [txidC]).map (fun (w, r) => (r, atBob w)) ==
  .ok (⟨1, []⟩, [])
-- a tentative witness mined: its position is stored
#guard (updateWitnesses aliceF worldB aliceO 0 []).map (fun (w, r) => (r, w.stock.ord? txidC)) ==
  .ok (⟨1, []⟩, (worldB.chain.resolver .bitcoinRegtest).resolveWitness txidC |>.toOption.map
    WitnessStatus.witnessOrd)
-- a mined witness below `afterHeight` is not asked about again
def aliceMined : Wallet := ((updateWitnesses aliceF worldB aliceO 0 []).toOption.get!).1
def worldB2 : World := { worldB with chain := worldB.chain.mine }
#guard (updateWitnesses aliceMined worldB2 aliceO 6 []).map (·.2) == .ok ⟨0, []⟩
#guard (updateWitnesses aliceMined worldB2 aliceO 5 []).map (·.2) == .ok ⟨1, []⟩
-- an indexer that does not answer: the witness keeps its status and is reported with
-- `StockError`'s text, which for an unresolved witness is its txid alone
def worldX : World := worldB.dropIndexer defaultIndexerUrl
def refused : String := "Connection refused (os error 111)"
#guard (updateWitnesses aliceF worldX aliceO 0 []).map (fun (w, r) =>
    (r.succeeded, r.failed, w.stock.ord? txidC)) ==
  .ok (0, [(txidC, toString txidC)], some .tentative)
#guard (updateWitnesses bob0 world2 ⟨0⟩ 0 []).map (·.2) == .error .offline

-- heights: mined, in the mempool, unknown
def utxoTx : Txid := o600.txid
#guard getTxHeight alice5 world2 aliceO (toString utxoTx) == .ok (some 2)
#guard getTxHeight alice5 worldM aliceO (toString txidC) == .ok none
#guard getTxHeight alice5 worldB aliceO (toString txidC) == .ok (some 5)
#guard getTxHeight alice5 world2 aliceO (toString txidC) == .ok none
#guard getTxHeight bob0 world2 ⟨0⟩ (toString utxoTx) == .error .offline
#guard getTxHeight alice5 world2 aliceO "invalidTxid" == .error .invalidTxid
#guard getTxHeight alice5 worldX aliceO (toString utxoTx) == .error (.network
  s!"unable to retrieve information from the resolver (TXID: Some({utxoTx})), {refused}")

/-! ## A donation ended in the database only -/

/-- Alice's donation of 600 to Bob's blind receive; she consumes its fascia, then writes the
consignments of its begin's PSBT (as a node opening a channel). -/
def donBegun : Wallet × SendBeginResult :=
  (alice5.sendBegin world2 aliceO [(usdt, [toBob])] true 1 1 (world2.now + 3600)).toOption.get!
def donTx : Txid := donBegun.2.psbt.txid
def donIdx : Nat := donBegun.2.batchTransferIdx.get!
def aliceDF : Wallet :=
  (consumeFascia donBegun.1 (opOf donBegun.1 donTx).fascia.get! none).toOption.get!
def createdD : Wallet × World :=
  (createConsignments aliceDF world2 (.ok donBegun.2.psbt)).toOption.get!
def aliceDC : Wallet := createdD.1
def signedD : Except String Psbt := aliceDC.signed donBegun.2.psbt
def donEnded : Result (Wallet × World × OperationResult) :=
  sendEndDbUpdateOnly aliceDC createdD.2 aliceO signedD

#guard aliceDF.stock.ord? donTx == some .tentative
#guard ((world2.filesOf alice5.walletDir).sentConsignmentAt? usdt donTx).isNone
#guard ((createdD.2.filesOf alice5.walletDir).sentConsignmentAt? usdt donTx).map
    (·.bundles.map (·.witnessId)) == some [donTx]
-- broadcast, waiting for confirmations, with the begin's batch and entropy
#guard donEnded.map (·.2.2) == .ok ⟨donTx, donIdx, donBegun.2.details.entropy⟩
#guard donEnded.map (fun (w, wd, _) => (statusOf w donIdx, (wd.chain.findMempool? donTx).isSome))
  == .ok (some .waitingConfirmations, true)
-- ended once only
#guard (donEnded >>= fun (w, wd, _) => sendEndDbUpdateOnly w wd aliceO signedD).map (·.2.2) ==
  .error (.cannotEndTransfer (toString donTx))
-- without its consignments
#guard (sendEndDbUpdateOnly donBegun.1 world2 aliceO (donBegun.1.signed donBegun.2.psbt)).map
    (·.2.2) == .error (.io Backup.notFound)
-- a send that is not a donation, another wallet's, offline, a PSBT that does not parse
#guard (sendEndDbUpdateOnly TransferScenario.begun.1 world2 aliceO
    (TransferScenario.begun.1.signed TransferScenario.begun.2.psbt)).map (·.2.2) ==
  .error (.wrongOperation (toString TransferScenario.begun.2.psbt.txid))
#guard (sendEndDbUpdateOnly bob1 world2 bobO signedD).map (·.2.2) ==
  .error (.unknownTransfer (toString donTx))
#guard (sendEndDbUpdateOnly bob0 world2 ⟨0⟩ (.error "")).map (·.2.2) == .error .offline
#guard (sendEndDbUpdateOnly aliceDC world2 aliceO (.error "bad")).map (·.2.2) ==
  .error (.invalidPsbt "bad")
-- `create_consignments` refusals: the PSBT, another wallet's, inputs without values
#guard (createConsignments aliceDF world2 (.error "bad")).map (·.1.pending.length) ==
  .error (.invalidPsbt "bad")
#guard (createConsignments bob1 world2 (.ok donBegun.2.psbt)).map (·.1.pending.length) ==
  .error (.unknownTransfer (toString donTx))
#guard (createConsignments aliceDF world2
    (.ok { donBegun.2.psbt with inputs := donBegun.2.psbt.inputs.map fun _ => {} })).map
    (·.1.pending.length) ==
  .error (.internal ("Error from bdk extracting TX: One of the inputs lacked value information " ++
    "(witness_utxo or non_witness_utxo)"))

/-! ## Wallet data -/

/-- Alice without her online session. -/
def aliceOff : Wallet := { alice5 with onlineId := none, indexer := none }
def vanillaOf (r : Result (Wallet × List LocalOutput)) : Result (List Outpoint) :=
  r.map (·.2.map (·.outpoint))
def vanilla5 : Outpoint := ⟨utxoTx, 5⟩
-- the vanilla keychain's unspents only, confirmed
#guard vanillaOf (listUnspentsVanilla alice5 world2 aliceO 1 false) == .ok [vanilla5]
-- an unconfirmed one counts at no confirmation only
def worldV : World :=
  { world2 with
    chain := { world2.chain with mempool := [mkTx [] [⟨700, alice5.vanillaScript 1⟩]] } }
#guard vanillaOf (listUnspentsVanilla alice5 worldV aliceO 1 false) == .ok [vanilla5]
#guard (vanillaOf (listUnspentsVanilla alice5 worldV aliceO 0 false)).map (·.length) == .ok 2
-- a skipped sync leaves BDK's view as it was
#guard vanillaOf (listUnspentsVanilla alice5 worldV aliceO 0 true) == .ok [vanilla5]
-- the sync needs the session; skipped, no check, but an offline wallet panics on confirmations
#guard vanillaOf (listUnspentsVanilla aliceOff world2 ⟨9⟩ 1 false) == .error .offline
#guard vanillaOf (listUnspentsVanilla aliceOff world2 ⟨9⟩ 0 true) == .ok [vanilla5]
#guard vanillaOf (listUnspentsVanilla aliceOff world2 ⟨9⟩ 1 true) == .error (.internal unwrapNone)

#guard isAssetKnown alice5 cid && !isAssetKnown alice5 fakeCid
-- media: none for the NIA, the CFA's terms media, the UDA token's media and attachments (the
-- same file twice listed once); an unknown asset
#guard listAssetMedia alice5 usdt == .ok []
#guard (cfaM.1 >>= fun (w, a) => listAssetMedia w a.assetId) ==
  .ok [mediaOf alice3 qrPng "image/png"]
#guard (udaM.1 >>= fun (w, a) => listAssetMedia w a.assetId) ==
  .ok [mediaOf alice3 fileTxt "text/plain", mediaOf alice3 qrPng "image/png"]
#guard listAssetMedia alice5 "rgb:none" == .error (.assetNotFound "rgb:none")
#guard getSendConsignmentPath alice5 usdt (toString donTx) == alice5.sendConsignmentPath usdt donTx
-- an absolute transfer id replaces the transfers directory, as `Path::join` does
#guard getSendConsignmentPath alice5 "rgb:x" "/tmp/t" == s!"/tmp/t/x/{consignmentFile}"

-- proxies: the supported protocol, another one, no answer
#guard checkProxyUrl wp url == .ok ()
#guard checkProxyUrl (world2.withProxy { (Proxy.Server.init url world2.now) with
    info := { (Proxy.Server.init url world2.now).info with protocolVersion := "0.2" } }) url ==
  .error (.invalidProxyProtocol "0.2")
#guard checkProxyUrl world2 url == .error (ProxyClient.unreachable url)

-- fascia files: exactly one fascia
#guard loadFascia "/f" (.file 9 (some fascia) false) == .ok fascia
#guard loadFascia "/f" .missing == .error (.internal s!"cannot read fascia /f: {Backup.notFound}")
#guard loadFascia "/f" .notRegular == .error (.internal s!"cannot read fascia /f: {isADirectory}")
#guard loadFascia "/f" (.file 9 none false) ==
  .error (.internal s!"cannot read fascia /f: {notAFascia}")
#guard loadFascia "/f" (.file 9 (some fascia) true) ==
  .error (.internal s!"cannot read fascia /f: {ContainerFile.notEntirelyConsumed}")

/-! ## A reject list on what Bob accepts -/

open RejectListWalletScenario (aliceRl rj o30 wr rlW0)

/-- Alice's IFA of 30 and 100, its list at a URL: the 30, alone on its UTXO, colored to Bob. -/
def rjCid : ContractId := (aliceRl.contractIdOf? rj).get!
def o30Utxo : Outpoint := ((aliceRl.stock.allocations rjCid).find? (·.2.2 == .amount 30)).get!.1
def rjConsumed : Wallet × Psbt × List Consignment :=
  (colorPsbtAndConsume aliceRl rlW0 (aliceRl.psbtOf (mkTx [o30Utxo] [⟨500, bobScript⟩]))
    (info (m := [(0, 30)]) (c := rjCid))).toOption.get!
def rjTxid : Txid := rjConsumed.2.1.tx.txid
def rjCons : Consignment := rjConsumed.2.2.headD default
-- two contracts in one coloring: a bundle each, one commitment, the seals by contract id
def both : Result (Psbt × Fascia × AssetBeneficiariesMap) :=
  colorPsbt aliceRl (aliceRl.psbtOf (mkTx [o600, o30Utxo] [⟨500, bobScript⟩]))
    { assetInfoMap := OrdMap.ofList [(rjCid, ⟨OrdMap.ofList [(0, 30)], some 7⟩),
        (cid, ⟨OrdMap.ofList [(0, 600)], some 7⟩)], staticBlinding := some 7 }
#guard both.map (fun (_, f, b) => (f.bundles.keys, b.map (·.1))) ==
  .ok ([cid, rjCid].mergeSort (compare · · != .gt), [cid, rjCid].mergeSort (compare · · != .gt))
#guard both.map (fun (p, _, _) => p.tx.outputs.map (·.script.isOpReturn)) == .ok [true, false]
-- one of them colored on a PSBT carrying the other's transition: the same commitment
def opretFirst : Psbt :=
  aliceRl.psbtOf (mkTx [o600, o30Utxo] [⟨0, .opReturn none⟩, ⟨500, bobScript⟩])
def rjTransitions : List Transition :=
  (both.toOption.map fun (_, f, _) => ((f.bundles.find? rjCid).map fun b =>
    b.knownTransitions.map (·.transition)).getD []).getD []
#guard (colorPsbt aliceRl opretFirst
    { assetInfoMap := OrdMap.ofList [(cid, ⟨OrdMap.ofList [(0, 600)], some 7⟩)]
      staticBlinding := some 7 }
    (rgbData := some (carrying opretFirst 0 7 rjTransitions))).map
    (fun (_, f, b) => (f, b.map (·.1)))
  == both.map fun (_, f, _) => (f, [cid])
/-- What Bob receives. -/
def received : Opout :=
  ⟨((rjCons.bundles.headD default).bundle.knownTransitions.headD default).opid, Schemas.osAsset, 0⟩
/-- The consignment in a world whose list serves `body`. -/
def worldRj (body : String) : World :=
  { wr body with fs := (wr body).fs.write cPath (.rgb (rjCons.save true) 1) }
def acceptRj (body : String) :=
  acceptTransferConsignment bob1 (worldRj body) bobO cPath (toString rjTxid) 1 777

-- what Bob receives rejected, or its history; an allowed opout shields its history
#guard (acceptRj (toString received)).map (·.2.2.1) ==
  .error (.consignmentRejected [toString received])
#guard (acceptRj (toString o30)).map (·.2.2.1) == .error (.consignmentRejected [toString received])
#guard (acceptRj s!"{o30}\n!{received}").map (·.2.2.1) == .ok [.fungible 30]
-- saved, the IFA's known circulating supply is what the consignment issued
#guard (saveNewAsset bob1 (worldRj "") bobO rjCons (toString rjTxid)).map (fun w =>
    (w.db.asset? rj).map (·.knownCirculatingSupply)) == .ok (some (some 130))

-- every wallet state of this file keeps the wallet invariants
#guard brokenStates scenario_wallets% == []
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.RustOnlyScenario
