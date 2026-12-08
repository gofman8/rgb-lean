import Rgb.Ops.Witness
import Rgb.Examples.Validation

/-!
# PSBT coloring scenarios
-/

namespace Rgb.Examples.PsbtScenario

open Rgb Rgb.Schemas Rgb.Examples.NiaValidation

def base : RgbPsbt := { tx := mkTx [utxoA] [⟨9000, .p2wpkh "issuer"⟩] }
/-- The signatures of the stored transitions. -/
def sigs (p : RgbPsbt) : List (Option Signature) :=
  p.transitions.values.filterMap fun | .val t => some t.signature | .raw _ => none

/-! ## Transitions and consumers -/

-- a transition pushed twice is added once; pushed alone, it is added, then found
#guard ((base.pushTransitions [t1, t1]).map (·.2)) == .ok 1
#guard ((base.pushTransition t1).bind fun (p, a) => (p.pushTransition t1).map fun (_, b) => (a, b))
  == .ok (true, false)
-- an empty push changes nothing
#guard (base.pushTransitions []) == .ok (base, 0)
-- two transitions spending the same opout: a double spend, nothing is pushed
#guard ((base.pushTransitions [t1, t1b]).map (·.2)) matches .error .doubleSpend
-- two copies of one transition signed by different keys do not merge, in one push or two
def signedBy (k : String) : Transition := { t1 with signature := some (Signature.sign k default) }
#guard (signedBy "k1").id == (signedBy "k2").id
#guard ((base.pushTransitions [signedBy "k1", signedBy "k2"]).map (·.2))
  == .error (.unrelatedTransitions t1.id t1.id (.signatureMismatch t1.id))
#guard (((base.pushTransitions [signedBy "k1"]).bind (·.1.pushTransitions [signedBy "k2"])).map
  (·.2)) == .error (.unrelatedTransitions t1.id t1.id (.signatureMismatch t1.id))
-- a signed copy merges with an unsigned one, which stays as it is
#guard (((base.pushTransitions [t1]).bind (·.1.pushTransitions [signedBy "k1"])).map
  fun (p, n) => (sigs p, n)) == .ok ([none], 0)
def pushed : RgbPsbt := ((base.pushTransitions [t1]).toOption.get!).1
-- the pushed transition is the consumer of its input
#guard pushed.rgbContractIds == [cid]
#guard pushed.rgbContractConsumers cid == .ok (OrdMap.ofList [(spendGenesis, t1.id)])
#guard pushed.rgbTransition t1.id == .ok (some t1) && pushed.rgbTransition t1b.id == .ok none
-- consumers set one by one: added, already there, or a double spend
#guard (base.setRgbContractConsumer cid spendGenesis t1.id).map (·.2) == .ok true
#guard (pushed.setRgbContractConsumer cid spendGenesis t1.id).map (·.2) == .ok false
#guard (pushed.setRgbContractConsumer cid spendGenesis t1b.id).map (·.2) == .error .doubleSpend
/-- Spends a second opout of the issuance. -/
def extra : Transition := { t1 with inputs := OrdSet.ofList [⟨genesis.id, osAsset, 1⟩] }
-- a batch: extras first, one priority for all, embedded in one push
def batch : Batch := { main := t1, extras := [extra] }
#guard batch.toList == [extra, t1]
#guard (batch.setPriority 7).toList.map (·.nonce) == [7, 7]
#guard ((base.rgbEmbed (batch.setPriority 7)).toOption.map fun p =>
  (p.rgbContractConsumers cid).map (·.size)) == some (.ok 2)
#guard (base.rgbEmbed { main := t1, extras := [t1b] }) matches .error (.rgb .doubleSpend)
-- an embed error's Display text is empty
#guard (EmbedError.rgb .doubleSpend).message == ""

/-! ## Data another tool wrote -/

/-- An output holding 32 bytes another tool wrote as the message of `cid`. -/
def rawMsg : PsbtOutput := { mpcMessages := OrdMap.ofList [(cid, .raw (List.replicate 32 7))] }
-- setting the message those bytes spell changes nothing; another message is refused
#guard (rawMsg.setMpcMessage cid ⟨rawDigest (List.replicate 32 7)⟩).map (·.2) == .ok false
#guard (rawMsg.setMpcMessage cid ⟨rawDigest (List.replicate 32 8)⟩).map (·.2)
  == .error .invalidKeyValue

-- a close method is one byte, 0 or 1; a method already set stays
#guard ({ base with closeMethod := some [1] } : RgbPsbt).rgbCloseMethod == .ok (some .tapretFirst)
#guard ({ base with closeMethod := some [2] } : RgbPsbt).rgbCloseMethod
  == .error .invalidCloseMethod
#guard ({ base with closeMethod := some [0, 0] } : RgbPsbt).rgbCloseMethod
  == .error .invalidCloseMethod
#guard ((base.setRgbCloseMethod .opretFirst).setRgbCloseMethod .tapretFirst).rgbCloseMethod
  == .ok (some .opretFirst)
-- consumers are items of 68 bytes: ids, then type and number little endian
def rawItem : Bytes := List.replicate 32 1 ++ [0xA0, 0x0F, 2, 0] ++ List.replicate 32 3
def rawConsumers (b : Bytes) : RgbPsbt := { base with consumers := OrdMap.ofList [(cid, .raw b)] }
#guard (rawConsumers rawItem).rgbContractConsumers cid == .ok (OrdMap.ofList
  [(⟨⟨rawDigest (List.replicate 32 1)⟩, osAsset, 2⟩, ⟨rawDigest (List.replicate 32 3)⟩)])
#guard (rawConsumers (rawItem.drop 1)).rgbContractConsumers cid
  == .error (.invalidOpoutAndOpidsData "Input data length 67 is not a multiple of 68")
#guard ((rawConsumers [1]).pushTransitions [t1]).map (·.2)
  == .error (.invalidOpoutAndOpidsData "Input data length 1 is not a multiple of 68")
#guard ((rawConsumers [1]).setRgbContractConsumer cid spendGenesis t1.id).map (·.2)
  == .error (.invalidOpoutAndOpidsData "Input data length 1 is not a multiple of 68")
-- transition data that does not decode
def rawT1 : RgbPsbt := { pushed with transitions := OrdMap.ofList [(t1.id, .raw [0])] }
#guard rawT1.rgbTransition t1.id == .error .invalidTransition
#guard (rawT1.pushTransitions [t1]).map (·.2) == .error .invalidTransition
#guard rawT1.rgbBundles.map (·.length) == .error .invalidTransition
-- transitions stored under ids that spend from each other: an inconsistency
def kA : OpId := ⟨Digest.of "key" ["a"]⟩
def kB : OpId := ⟨Digest.of "key" ["b"]⟩
def cyclic : RgbPsbt :=
  { base with
    transitions := OrdMap.ofList
      [ (kA, .val { t1 with inputs := OrdSet.ofList [⟨kB, osAsset, 0⟩] })
      , (kB, .val { t1 with inputs := OrdSet.ofList [⟨kA, osAsset, 0⟩] }) ]
    consumers := OrdMap.ofList [(cid, .val (OrdMap.ofList
      [(⟨kB, osAsset, 0⟩, kA), (⟨kA, osAsset, 0⟩, kB)]))] }
#guard cyclic.rgbBundles.map (·.length) == .error .knownTransitionsInconsistency

/-! ## MPC keys of an output -/

def out0 : PsbtOutput := {}
-- entropy: set, the same again, another value, after a commitment
#guard (out0.setMpcEntropy 5).map (·.2) == .ok true
#guard ((out0.setMpcEntropy 5).bind (·.1.setMpcEntropy 5)).map (·.2) == .ok false
#guard ((out0.setMpcEntropy 5).bind (·.1.setMpcEntropy 6)).map (·.2) == .error .invalidKeyValue
#guard (({ out0 with mpcCommitment := some default } : PsbtOutput).setMpcEntropy 5).map (·.2)
  == .error .finalized
-- a value that is not eight bytes reads as none
#guard ({ out0 with mpcEntropy := some [1, 2, 3] } : PsbtOutput).mpcEntropy? == none
#guard ({ out0 with mpcEntropy := some (Bytes.le 5 8) } : PsbtOutput).mpcEntropy? == some 5
-- messages: the same rules, per contract
def bid : BundleId := ⟨Digest.of "bundle" ["1"]⟩
#guard ((out0.setMpcMessage cid bid).bind (·.1.setMpcMessage cid bid)).map (·.2) == .ok false
#guard ((out0.setMpcMessage cid bid).bind (·.1.setMpcMessage cid default)).map (·.2)
  == .error .invalidKeyValue
#guard (({ out0 with mpcCommitment := some default } : PsbtOutput).setMpcMessage cid bid).map (·.2)
  == .error .finalized
-- a message another tool wrote must be 32 bytes
#guard ({ out0 with mpcMessages := OrdMap.ofList [(cid, .raw [1])] } : PsbtOutput).messageMap
  == .error .invalidKeyValue
-- the host and its flag
#guard (out0.setOpretHost.2, out0.setOpretHost.1.setOpretHost.2) == (false, true)
#guard (out0.setTapretHost.2, out0.setTapretHost.1.setTapretHost.2) == (false, true)

/-! ## Committing by opret -/

-- with no OP_RETURN output, the host is a new output at index 0
#guard (base.setOpretHost.1.output 0).opretHost && base.setOpretHost.1.tx.outputs.length == 2
  && !base.setOpretHost.2
-- committing checks in rgb-psbt-utils' order: bundles, close method, host, contracts, outputs
#guard ({ tx := base.tx } : RgbPsbt).commit matches .error (.rgb .noCloseMethod)
#guard pushed.commit matches .error (.rgb .noCloseMethod)
/-- A consumer of the issuance whose transition is absent. -/
def orphan : RgbPsbt :=
  { tx := base.tx
    consumers := OrdMap.ofList [(cid, .val (OrdMap.ofList [(spendGenesis, t1.id)]))] }
-- its bundle fails before the missing close method
#guard (orphan.commit.map fun _ => ()) == .error (.rgb (.invalidTransitionsNumber cid 0))
#guard (pushed.setRgbCloseMethod .opretFirst).commit
  matches .error (.rgb (.noHostOutput .opretFirst))
-- without host and contracts, the host is missed first
#guard (({ tx := base.tx } : RgbPsbt).setRgbCloseMethod .opretFirst).commit
  matches .error (.rgb (.noHostOutput .opretFirst))
#guard (base.setOpretHost.1.setRgbCloseMethod .opretFirst).commit matches .error (.rgb .noContracts)
-- an opret host is no tapret host
#guard (pushed.setOpretHost.1.setRgbCloseMethod .tapretFirst).commit
  matches .error (.rgb (.noHostOutput .tapretFirst))
def ready : RgbPsbt :=
  ((pushed.setOpretHost.1.setRgbCloseMethod .opretFirst).setMpcEntropy 0 5).toOption.get!.1
#guard ({ ready with modifiable := true } : RgbPsbt).commit
  matches .error (.dbc .txOutputsModifiable)
/-- `p` committing by opret with output `h` flagged as host. -/
def hostAt (p : RgbPsbt) (h : Nat) : RgbPsbt :=
  (p.setRgbCloseMethod .opretFirst).updateOutput h (·.setOpretHost.1)
-- the commitment goes into the first OP_RETURN output, which must exist and be the host
#guard (hostAt pushed 0).commit matches .error (.dbc (.noProperOutput .opretFirst))
/-- `pushed` with an `OP_RETURN` output after its payment. -/
def opretLast : RgbPsbt :=
  { pushed with tx := { pushed.tx with outputs := pushed.tx.outputs ++ [⟨0, .opReturn none⟩] } }
#guard (hostAt opretLast 0).commit matches .error (.dbc (.opret .opretProhibited))
-- the refused commit leaves the message on the host and the MPC commitment on the OP_RETURN
-- output, so the next commit of that PSBT is refused as finalized
def leftover : RgbPsbt := ((hostAt opretLast 0).commitState).2
#guard (leftover.output 0).mpcMessages.keys == [cid] && leftover.committedOutputs == [1]
#guard leftover.commit matches .error (.dbc (.mpc .finalized))
/-- `opretLast` with a second `OP_RETURN` output, before the payment. -/
def twoOpret : RgbPsbt :=
  let outputs := ⟨0, .opReturn none⟩ :: opretLast.tx.outputs
  { opretLast with tx := { opretLast.tx with outputs } }
-- a host on the second `OP_RETURN` output is refused; on the first, it takes the commitment
#guard (hostAt twoOpret 2).commit matches .error (.dbc (.opret .opretProhibited))
#guard ((hostAt twoOpret 0).commit.map (·.1.committedOutputs)) == .ok [0]
-- a commit takes the host flag off; flagged again, the host holds the commitment and is final
def committed : RgbPsbt := (ready.commit.toOption.get!).1
#guard !(committed.output 0).opretHost && committed.committedOutputs == [0]
#guard committed.commit matches .error (.rgb (.noHostOutput .opretFirst))
#guard committed.setOpretHost.1.commit matches .error (.rgb (.mpc .finalized))
-- a commit with no entropy set takes the one it draws, and sets it
def drawn : Except CommitError (RgbPsbt × Fascia) :=
  (pushed.setOpretHost.1.setRgbCloseMethod .opretFirst).commit (fresh := 5)
#guard drawn.map (·.2) == ready.commit.map (·.2)
#guard drawn.map (fun (q, _) => (q.output 0).mpcEntropy?) == .ok (some 5)
-- an entropy that does not read as eight bytes is not replaced: the commit is refused
#guard (ready.updateOutput 0 ({ · with mpcEntropy := some [5] })).commit
  matches .error (.dbc (.mpc .invalidKeyValue))
-- a minimum depth deepens the tree; a value that is not one byte is ignored; past 31, a panic
def depthOf (p : RgbPsbt) : Except CommitError (Option Nat) :=
  p.commit.map fun (_, f) => (f.sealWitness.mpcBlock.proof? cid).map (·.path.length)
#guard depthOf ready == .ok (some 3)
#guard depthOf (ready.updateOutput 0 ({ · with mpcMinTreeDepth := some [5] })) == .ok (some 5)
#guard depthOf (ready.updateOutput 0 ({ · with mpcMinTreeDepth := some [5, 0] })) == .ok (some 3)
#guard depthOf (ready.updateOutput 0 ({ · with mpcMinTreeDepth := some [32] }))
  == .error (.panic "provided value exceeds Self::MAX")
/-- The witness bundle of the committed fascia. -/
def committedWb : Option WitnessBundle := ready.commit.toOption.bind (·.2.witnessBundle? cid)
-- the committed witness carries the bundle's commitment: the transfer of `t1` in it is valid
#guard committedWb.any fun wb => wb.bundle.knownTransitions.map (·.opid) == [t1.id] &&
  (validateT [wb] ((chain.resolver .bitcoinRegtest).withConsignmentTxes [wb.tx])) matches .ok _

/-! ## Committing by tapret -/

def tapOut : TxOut := ⟨9000, .p2tr (tapTweak "ikey" none)⟩
def change : TxOut := ⟨546, .p2wpkh "issuer"⟩
/-- `t1` pushed into a PSBT with `outputs`, committing by tapret on output `host`, flagged as
tapret host with internal key `ikey` and entropy 5. -/
def tapPsbt (outputs : List TxOut) (host : Nat) : RgbPsbt :=
  let p := (((({ tx := mkTx [utxoA] outputs } : RgbPsbt).pushTransitions [t1]).toOption.get!).1)
  let p := (p.setRgbCloseMethod .tapretFirst).updateOutput host fun o =>
    { o.setTapretHost.1 with tapInternalKey := some "ikey" }
  (p.setMpcEntropy host 5).toOption.get!.1
def tapReady : RgbPsbt := tapPsbt [tapOut, change] 0
def tapCommitted : Except CommitError (RgbPsbt × Fascia) := tapReady.commit
-- the output key commits through the tapret leaf (nonce 0); the proof is the internal key
#guard tapCommitted.toOption.any fun (q, f) => match (q.output 0).mpcCommitment with
  | some c => q.tx.outputs.map (·.script) == [tapretScript "ikey" c, change.script] &&
    f.sealWitness.dbcProof == .tapret { internalKey := "ikey" } && !(q.output 0).tapretHost &&
    (q.output 0).tapretCommitment? == .ok ⟨c, 0⟩
  | none => false
-- the witness carries the bundle's commitment: the transfer of `t1` in it is valid
#guard (tapCommitted.toOption.bind (·.2.witnessBundle? cid)).any fun wb =>
  (validateT [wb] ((chain.resolver .bitcoinRegtest).withConsignmentTxes [wb.tx])) matches .ok _
-- the commitment goes into the first taproot output, which must exist and be the host
#guard (tapPsbt [change] 0).commit matches .error (.dbc (.noProperOutput .tapretFirst))
def secondHost : RgbPsbt := tapPsbt [tapOut, ⟨1000, .p2tr (tapTweak "other" none)⟩] 1
#guard secondHost.commit matches .error (.dbc (.tapret .tapretProhibited))
#guard secondHost.commitState.2.committedOutputs == [0]
-- a tap tree, a missing internal key, a commitment already there
#guard (tapReady.updateOutput 0 ({ · with tapTree := some [.other "s"] })).commit
  matches .error (.dbc (.tapret .tapTreeNonEmpty))
def noKey : RgbPsbt := tapReady.updateOutput 0 ({ · with tapInternalKey := none })
#guard noKey.commit matches .error (.dbc (.tapret .noInternalKey))
-- the refused commit leaves the tapret leaf in the output's tap tree
def noKeyLeft : PsbtOutput := noKey.commitState.2.output 0
#guard noKeyLeft.tapTree.any fun l =>
  l.map some == [noKeyLeft.mpcCommitment.map fun c => TapretCommitment.script ⟨c, 0⟩]
#guard (tapReady.updateOutput 0 ({ · with tapretCommitment := some (.raw []) })).commit
  matches .error (.dbc (.tapret .outputAlreadyHasCommitment))
-- flagged again, the committed host is final
#guard tapCommitted.toOption.any fun (q, _) =>
  (q.updateOutput 0 (·.setTapretHost.1)).commit matches .error (.rgb (.mpc .finalized))
-- the commitment as another tool wrote it: 32 bytes and the nonce
#guard ({} : PsbtOutput).tapretCommitment? == .error .noCommitment
def written (b : Bytes) : PsbtOutput := { tapretCommitment := some (.raw b) }
#guard (written (List.replicate 32 7 ++ [1])).tapretCommitment?
  == .ok ⟨rawDigest (List.replicate 32 7), 1⟩
#guard (written (List.replicate 32 7)).tapretCommitment? == .error .invalidCommitment
-- an OP_RETURN output before the taproot one: the PSBT commits, consensus refuses the proof
#guard (tapPsbt [⟨0, .opReturn none⟩, tapOut] 1).commit.toOption.any fun (q, f) =>
  match (q.output 1).mpcCommitment with
  | some c => f.sealWitness.dbcProof.verify c q.tx == .error (.methodMismatch .opretFirst)
  | none => false
-- the flag asking for the tapret host on change
#guard !base.tapretHostOnChange && base.setRgbTapretHostOnChange.tapretHostOnChange

/-! ## Terminal derivations -/

#guard Terminal.parse "&1/2" == .ok ⟨1, 2⟩ && toString (⟨1, 2⟩ : Terminal) == "&1/2"
#guard Terminal.parse "&&+7/4294967295" == .ok ⟨7, 4294967295⟩
#guard Terminal.parse "1/2" == .error .noKeychain
#guard Terminal.parse "&1/2/3" == .error (.invalidComponents "&1/2/3")
#guard Terminal.parse "&1" == .error (.invalidComponents "&1")
#guard Terminal.parse "&256/1" == .error (.invalidTerminal .posOverflow)
#guard Terminal.parse "&1/4294967296" == .error (.invalidTerminal .posOverflow)
#guard Terminal.parse "&a/1" == .error (.invalidTerminal .invalidDigit)
#guard Terminal.parse "&-1/1" == .error (.invalidTerminal .invalidDigit)
#guard Terminal.parse "&/1" == .error (.invalidTerminal .empty)
-- from a derivation path: the index, then the keychain (a byte), popped off the reversed path,
-- so the first two steps; a path from the master key has a hardened keychain step
#guard Terminal.ofPath [0x80000054, 0x80000000, 1, 5] == none
#guard Terminal.ofPath [5, 1, 0x80000000] == some ⟨1, 5⟩
#guard Terminal.ofPath [5, 256] == none && Terminal.ofPath [5] == none
#guard ({ derivations := [[5, 1, 0], [5, 1, 9]] } : PsbtOutput).terminalDerivation == some ⟨1, 5⟩
#guard ({ derivations := [[0, 1, 5], [9, 1, 5]] } : PsbtOutput).terminalDerivation == none
#guard ({ derivations := [[5, 1], [6, 1]] } : PsbtOutput).terminalDerivation == none
-- the Display texts of terminal parse errors
#guard [Terminal.parse "1/2", Terminal.parse "&a/1", Terminal.parse "&1"].map
    (fun r => match r with | .error e => e.message | .ok _ => "")
  == ["terminal derivation path must start with keychain index prefixed with '&'.",
    "keychain or index in terminal derivation path is not a number.",
    "derivation path '&1' is not a terminal path - terminal path must contain exactly two " ++
      "components."]

end Rgb.Examples.PsbtScenario
