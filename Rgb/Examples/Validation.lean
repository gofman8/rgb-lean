import Rgb.Schemas.Standard
import Rgb.Ops.Witness

/-!
# Consensus validation scenarios (NIA)

An issuer creates a non-inflatable asset on one of its outputs and transfers
600 of 1000 units to a receiver's concealed seal, keeping 400 as change on an
output of the witness transaction. Each check below states what consensus
accepts or refuses, and why.
-/

namespace Rgb.Examples.NiaValidation

open Rgb Rgb.Schemas

def fundA : Chain × Outpoint := Chain.fund {} (.p2wpkh "issuer") 10000 0
def fundB : Chain × Outpoint := fundA.1.fund (.p2wpkh "receiver") 1000 1
def chain : Chain := fundB.1
def utxoA : Outpoint := fundA.2
def utxoB : Outpoint := fundB.2

def spec : AssetSpec := ⟨⟨"USDT"⟩, ⟨"Tether USD"⟩, none, .centiMicro⟩
def terms : ContractTerms := ⟨⟨"terms"⟩, none⟩

def mkGenesis (issued : UInt64) (assigned : UInt64) : Genesis :=
  { schemaId := nia.schemaId, timestamp := 1713261744, chainNet := .bitcoinRegtest
    globals := OrdMap.ofList
      [ (gsNominal, [⟨.assetSpec spec⟩]), (gsTerms, [⟨.contractTerms terms⟩])
      , (gsIssuedSupply, [⟨.amount issued⟩]) ]
    assignments := OrdMap.ofList [(osAsset, .fungible [(.revealed ⟨utxoA.txid, utxoA.vout, 1⟩, ⟨assigned⟩)])] }

def genesis : Genesis := mkGenesis 1000 1000
def cid : ContractId := genesis.contractId
def cfg : ValidationConfig := { chainNet := .bitcoinRegtest }

def contractOf (g : Genesis) : Consignment := { transfer := false, genesis := g }

-- the schema rules are consistent: every routine's library is present
#guard (SchemaRules.make nia [niaLib]) matches .ok _
#guard (SchemaRules.make nia []) matches .error (.scriptAbsent _)
-- the NIA script keeps the rgb-schemas offsets: genesis routine at byte 9, 33 bytes in total
#guard niaLib.byteLen == 33 && niaLib.offsets.contains 9
-- the issuance is valid
#guard ((contractOf genesis).validate false niaRules .dumb cfg) matches .ok _
-- genesis must assign exactly the issued supply (script error 1)
#guard ((contractOf (mkGenesis 1000 999)).validate false niaRules .dumb cfg)
  == .error (.invalidConsignment (.scriptFailure (mkGenesis 1000 999).id (some 1)))
-- a contract consignment is validated against its own chain network
#guard ((contractOf genesis).validate false niaRules .dumb { chainNet := .bitcoinMainnet })
  == .error (.invalidConsignment (.contractChainNetMismatch .bitcoinMainnet))
-- and against the schema it names
#guard ((contractOf genesis).validate false cfaRules .dumb cfg)
  == .error (.invalidConsignment (.schemaMismatch nia.schemaId cfa.schemaId))
-- a contract is not a transfer
#guard ((contractOf genesis).validate true niaRules .dumb cfg)
  == .error (.invalidConsignment (.custom "invalid consignment type"))
-- `SchemaRules.make` refuses rules without a routine's library, for every standard schema;
-- only hand-built rules reach the validator's own check (`SchemaRules.make_finds_routines`)
#guard Schemas.all.all fun r => (SchemaRules.make r.schema []) matches .error (.scriptAbsent _)
#guard ((contractOf genesis).validate false { niaRules with scripts := [] } .dumb cfg)
  == .error (.invalidConsignment (.missingScript genesis.id niaLib.id))
-- an indexer on signet serves a contract on custom signet: they share the genesis block
def customSignet : Genesis := { genesis with chainNet := .bitcoinSignetCustom }
#guard ((contractOf customSignet).validate false niaRules (chain.resolver .bitcoinSignet)
  { chainNet := .bitcoinSignetCustom }) matches .ok _
-- the other way round on Esplora and bitcoind, which compare chain hashes only; an Electrum
-- server on custom signet refuses, as it fetches a transaction of default signet
#guard ((chain.resolver .bitcoinSignetCustom).checkChainNet .bitcoinSignet) matches .ok ()

/-! ## A transfer -/

def bobSeal : GraphSeal := GraphSeal.ofOutpoint utxoB 42
def changeSeal : GraphSeal := GraphSeal.witnessVout 1 7
def spendGenesis : Opout := ⟨genesis.id, osAsset, 0⟩

def mkTransfer (toBob change : UInt64) (inputs : List Opout := [spendGenesis]) : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := OrdSet.ofList inputs
    assignments := OrdMap.ofList [(osAsset, .fungible
      [(.concealed bobSeal.conceal, ⟨toBob⟩), (.revealed changeSeal, ⟨change⟩)])] }

def witnessTx (spend : List Outpoint := [utxoA]) : Tx :=
  mkTx spend [⟨0, .opReturn none⟩, ⟨546, .p2wpkh "issuer"⟩, ⟨9000, .p2wpkh "issuer-btc"⟩]

def wbOf (t : Transition) (tx : Tx := witnessTx) : WitnessBundle :=
  ((commitBundles tx [(cid, TransitionBundle.ofTransitions [t])] 5).toOption.bind
    (·.witnessBundle? cid)).getD default

def transferOf (bundles : List WitnessBundle) : Consignment := { transfer := true, genesis, bundles }

def t1 : Transition := mkTransfer 600 400
def wb1 : WitnessBundle := wbOf t1
/-- The receiver validates before the witness is broadcast: the consignment's
witness resolves as tentative. -/
def resolver : Resolver := (chain.resolver .bitcoinRegtest).withConsignmentTxes [wb1.tx]

def validateT (bundles : List WitnessBundle) (r : Resolver := resolver) (c : ValidationConfig := cfg) :=
  (transferOf bundles).validate true niaRules r c

-- the transfer is valid, with the witness tentative
#guard (validateT [wb1]).map (·.status.txOrdMap) == .ok [(wb1.tx.txid, .tentative)]
-- a contract consignment carries no bundles
#guard { contractOf genesis with bundles := [wb1] }.validate false niaRules .dumb cfg
  == .error (.invalidConsignment (.custom "contract consignment must not contain bundles"))
-- the receiver finds its allocation by its concealed seal
#guard ((transferOf [wb1]).assignmentsTo [bobSeal.conceal] []).map (·.opout) == [⟨t1.id, osAsset, 0⟩]
-- inputs must equal outputs (script error 0)
#guard validateT [wbOf (mkTransfer 600 500)]
  == .error (.invalidConsignment (.scriptFailure (mkTransfer 600 500).id (some 0)))
-- a zero-amount output is refused by the same check
#guard validateT [wbOf (mkTransfer 1000 0)]
  == .error (.invalidConsignment (.scriptFailure (mkTransfer 1000 0).id (some 0)))
-- an input must be a known, revealed, unspent output
def bogus : Opout := ⟨genesis.id, osAsset, 1⟩
#guard validateT [wbOf (mkTransfer 600 400 [bogus])]
  == .error (.invalidConsignment (.noPrevState (mkTransfer 600 400 [bogus]).id bogus))
-- the witness must spend the input seal
#guard validateT [wbOf t1 (witnessTx [utxoB])]
  == .error (.invalidConsignment (.sealsInvalid (TransitionBundle.ofTransitions [t1]).bundleId
      (wbOf t1 (witnessTx [utxoB])).tx.txid (.witnessNotClosingSeal utxoA)))
-- the witness must carry the commitment
def uncommitted : WitnessBundle := { wb1 with tx := witnessTx }
#guard (transferOf [uncommitted]).validate true niaRules
    ((chain.resolver .bitcoinRegtest).withConsignmentTxes [uncommitted.tx]) cfg
  == .error (.invalidConsignment (.sealsInvalid wb1.bundle.bundleId uncommitted.tx.txid (.dbc .invalidOpretScript)))
-- spending the same output twice is a double spend
def t1b : Transition := { mkTransfer 600 400 with nonce := 1 }
def wb1b : WitnessBundle := wbOf t1b (witnessTx [utxoA, utxoB])
#guard (transferOf [wb1, wb1b]).validate true niaRules
    ((chain.resolver .bitcoinRegtest).withConsignmentTxes [wb1.tx, wb1b.tx]) cfg
  == .error (.invalidConsignment (.noPrevState t1b.id spendGenesis))
-- a transition type the schema does not define is refused
def burnT : Transition := { t1 with transitionType := tsBurn }
#guard validateT [wbOf burnT] == .error (.invalidConsignment (.schemaUnknownTransitionType burnT.id tsBurn))
-- state of the wrong kind is refused
def voidT : Transition := { t1 with assignments := OrdMap.ofList [(osAsset, .declarative [.revealed changeSeal])] }
#guard validateT [wbOf voidT]
  == .error (.invalidConsignment (.stateTypeMismatch voidT.id osAsset .fungible .void))
-- a transfer may not add global state
def globT : Transition := { t1 with globals := OrdMap.ofList [(gsIssuedSupply, [⟨.amount 5⟩])] }
#guard validateT [wbOf globT]
  == .error (.invalidConsignment (.schemaUnknownGlobalStateType globT.id gsIssuedSupply))
-- a transition of another contract, or listed under another id, is refused
def otherCid : ContractId := ⟨Digest.of "contract" ["other"]⟩
def foreignT : Transition := { t1 with contractId := otherCid }
def foreign : WitnessBundle := { wb1 with bundle.knownTransitions := [⟨foreignT.id, foreignT⟩] }
#guard validateT [foreign] == .error (.invalidConsignment (.contractMismatch foreignT.id otherCid))
def misnamed : WitnessBundle :=
  let kts := wb1.bundle.knownTransitions.map ({ · with opid := t1b.id })
  { wb1 with bundle.knownTransitions := kts }
#guard validateT [misnamed] == .error (.invalidConsignment (.transitionIdMismatch t1b.id t1.id))
-- the bundle's input map must give each input to the transition that spends it
def remapped : WitnessBundle :=
  { wb1 with bundle.inputMap := wb1.bundle.inputMap.insert spendGenesis t1b.id }
#guard validateT [remapped] == .error (.invalidConsignment
  (.inputMapTransitionMismatch remapped.bundle.bundleId t1.id spendGenesis))
-- the witness needs an output to carry the commitment
def noDbc : WitnessBundle := { wb1 with tx := mkTx [utxoA] [⟨9000, .p2wpkh "issuer"⟩] }
#guard validateT [noDbc] == .error (.invalidConsignment (.noDbcOutput noDbc.tx.txid))
-- the seals come before the output rule: a witness spending no seal fails on the seal
def noDbcNoSpend : WitnessBundle := { wb1 with tx := mkTx [utxoB] [⟨9000, .p2wpkh "issuer"⟩] }
#guard validateT [noDbcNoSpend] == .error (.invalidConsignment
  (.sealsInvalid wb1.bundle.bundleId noDbcNoSpend.tx.txid (.witnessNotClosingSeal utxoA)))
-- the anchor's MPC proof must place the bundle at the contract's position
def badMpc : WitnessBundle := { wb1 with anchor.mpcProof.pos := wb1.anchor.mpcProof.pos + 1 }
#guard match validateT [badMpc] with
  | .error (.invalidConsignment (.mpcInvalid b t _)) => b == wb1.bundle.bundleId && t == wb1.tx.txid
  | _ => false
-- its DBC proof must be of the method of the witness's first commitment output
def tapretAnchor : WitnessBundle := { wb1 with anchor.dbcProof := .tapret default }
#guard validateT [tapretAnchor]
  == .error (.invalidConsignment (.invalidProofType wb1.tx.txid .tapretFirst))
-- behind a taproot output the opret proof does not verify: that output comes first
def behindTaproot : WitnessBundle :=
  { wb1 with tx.outputs := ⟨330, .p2tr (Digest.of "key" ["k"])⟩ :: wb1.tx.outputs }
#guard (wb1.anchor.mpcProof.convolve cid wb1.bundle.bundleId).toOption.map
    (DbcProof.opret.verify · behindTaproot.tx) == some (.error (.methodMismatch .tapretFirst))
#guard validateT [behindTaproot]
    ((chain.resolver .bitcoinRegtest).withConsignmentTxes [behindTaproot.tx])
  == .error (.invalidConsignment (.invalidProofType behindTaproot.tx.txid .opretFirst))
-- a bundle given twice spends its inputs again, which are spent already
#guard validateT [wb1, wb1] == .error (.invalidConsignment (.noPrevState t1.id spendGenesis))
-- a witness the resolver cannot find makes the consignment invalid
#guard validateT [wb1] (chain.resolver .bitcoinRegtest)
  == .error (.invalidConsignment (.sealNoPubWitness wb1.bundle.bundleId wb1.tx.txid))
-- so does an archived one; a resolver answering with another transaction fails
def answering (tx : Tx) (ord : WitnessOrd) : Resolver :=
  { resolver with resolveWitness := fun _ => .ok (.resolved tx ord) }
#guard validateT [wb1] (answering wb1.tx .archived)
  == .error (.invalidConsignment (.sealNoPubWitness wb1.bundle.bundleId wb1.tx.txid))
#guard validateT [wb1] (answering noDbc.tx .tentative)
  == .error (.resolverError (.idMismatch noDbc.tx.txid wb1.tx.txid))
-- the dumb resolver serves contracts only: it resolves no witness
#guard validateT [wb1] .dumb == .error (.resolverError
  (.resolverIssue (some wb1.tx.txid) "DumbResolver resolves no witness"))
-- a claim that validation never asked about cannot be confirmed
#guard (((transferOf [wb1]).validateDeterministic true niaRules cfg).bind
    (·.resolveClaim (.lock t1.id wb1.tx.txid 600 1))).map (fun _ => ()) == .error .unknownClaim
-- a resolver on another network is refused
#guard validateT [wb1] ((chain.resolver .bitcoinMainnet).withConsignmentTxes [wb1.tx])
  == .error (.resolverError .wrongChainNet)

/-! ## A witness-output seal -/

/-- A second transfer of the change, on output 1 of the transfer's witness, to the same seal. -/
def t2 : Transition :=
  { contractId := cid, transitionType := tsTransfer, inputs := OrdSet.ofList [⟨t1.id, osAsset, 1⟩]
    assignments := OrdMap.ofList [(osAsset, .fungible [(.revealed changeSeal, ⟨400⟩)])] }
/-- `t2` in a witness spending output `vout` of the transfer's witness, then the validation of
both transfers. -/
def chained (vout : UInt32) : WitnessBundle × Except ValidationError ValidConsignment :=
  let wb := wbOf t2 (witnessTx [⟨wb1.tx.txid, vout⟩])
  (wb, validateT [wb1, wb] ((chain.resolver .bitcoinRegtest).withConsignmentTxes [wb1.tx, wb.tx]))
-- the change seal is output 1 of the witness that created it: a witness spending it closes it
#guard (chained 1).1.bundle.knownTransitions.map (·.opid) == [t2.id] &&
  ((chained 1).2.map fun v => v.status.txOrdMap.length) == .ok 2
-- a witness spending another output of that transaction does not
#guard (chained 2).2.map (·.status) == .error (.invalidConsignment (.sealsInvalid
  (chained 2).1.bundle.bundleId (chained 2).1.tx.txid (.witnessNotClosingSeal ⟨wb1.tx.txid, 1⟩)))

/-! ## A transition without inputs -/

/-- NIA with a link right moved by a transfer that may have no inputs, as IFA's transfer may. -/
def linkNia : Schema := { nia with
  ownedTypes := OrdMap.ofList [(osAsset, asset), (osLink, linkRight)]
  transitions := OrdMap.ofList
    [ (tsTransfer, ⟨Schemas.transferOf osAsset .onceOrMore (some niaTransferSite), "transfer"⟩)
    , (tsTransferLink, ⟨Schemas.transferOf osLink .noneOrMore none, "transferLink"⟩) ] }
def linkGenesis : Genesis := { genesis with schemaId := linkNia.schemaId }
def linkCid : ContractId := linkGenesis.contractId
/-- The witness bundle of `t` alone, for that contract. -/
def linkWb (t : Transition) (tx : Tx) : WitnessBundle :=
  ((commitBundles tx [(linkCid, TransitionBundle.ofTransitions [t])] 5).toOption.bind
    (·.witnessBundle? linkCid)).getD default
/-- A transition without inputs (a stated bound), a link right on output 1 of its witness. -/
def noInputs : Transition :=
  { contractId := linkCid, transitionType := tsTransferLink, inputs := {},
    assignments := OrdMap.ofList [(osLink, .declarative [.revealed (GraphSeal.witnessVout 1 3)])] }
/-- That transition in the bundle of a transfer of the genesis output: a bundle's id, so its
anchor, depends on its input map only. -/
def noInputsWb : WitnessBundle :=
  let spend : Transition := { mkTransfer 600 400 with
    contractId := linkCid, inputs := OrdSet.ofList [⟨linkGenesis.id, osAsset, 0⟩] }
  { linkWb spend witnessTx with bundle.knownTransitions := [⟨noInputs.id, noInputs⟩] }
/-- A transfer of its link right. -/
def linkMove : Transition :=
  { noInputs with
    inputs := OrdSet.ofList [⟨noInputs.id, osLink, 0⟩]
    assignments := OrdMap.ofList [(osLink, .declarative [.revealed (GraphSeal.witnessVout 1 4)])] }
def linkMoveWb : WitnessBundle := linkWb linkMove (witnessTx [⟨noInputsWb.tx.txid, 1⟩])
def validateLink (bundles : List WitnessBundle) : Except ValidationError ValidConsignment :=
  ({ transfer := true, genesis := linkGenesis, bundles } : Consignment).validate true
    ⟨linkNia, [niaLib]⟩
    ((chain.resolver .bitcoinRegtest).withConsignmentTxes [noInputsWb.tx, linkMoveWb.tx]) cfg
-- it validates, and its link right moves
#guard (validateLink [noInputsWb, linkMoveWb]).map (·.status.validity) == .ok .valid
-- validated again after the move, it makes the right spendable again: the move, validated again,
-- spends it twice
#guard validateLink [noInputsWb, linkMoveWb, noInputsWb, linkMoveWb]
  == .error (.invalidConsignment (.cyclicGraph ⟨noInputs.id, osLink, 0⟩))
-- with inputs, a bundle given twice finds its inputs spent first (`noPrevState`)
#guard validateLink [noInputsWb, linkMoveWb, linkMoveWb]
  == .error (.invalidConsignment (.noPrevState linkMove.id ⟨noInputs.id, osLink, 0⟩))

/-! ## Confirmation and safe height -/

def mined : Chain := ((chain.broadcast (chain.ownerSigned wb1.tx)).toOption.getD chain).mine
-- once mined, the witness resolves with its height
#guard (validateT [wb1] (mined.resolver .bitcoinRegtest)).map (·.status.txOrdMap)
  == .ok [(wb1.tx.txid, .mined ⟨.bitcoin, 3, 1700001200⟩)]
-- with a safe height below the witness, it is reported as unsafe history (a warning)
#guard (validateT [wb1] (mined.resolver .bitcoinRegtest) { cfg with safeHeight := some 2 }).map
    (·.status.warnings) == .ok [.unsafeHistory [(3, [wb1.tx.txid])]]
#guard (validateT [wb1] (mined.resolver .bitcoinRegtest) { cfg with safeHeight := some 3 }).map
    (·.status.validity) == .ok .valid
-- an SPV proof shipped with the bundle gives the position without the indexer
def wbSpv : WitnessBundle := { wb1 with spvProof := mined.spvProof? wb1.tx.txid }
#guard (validateT [wbSpv] (mined.resolver .bitcoinRegtest)).map (·.status.txOrdMap)
  == .ok [(wb1.tx.txid, .mined ⟨.bitcoin, 3, 1700001200⟩)]
-- a proof against another block is only a warning: the indexer gives the position
def wbBadSpv : WitnessBundle :=
  { wb1 with spvProof := wbSpv.spvProof.map ({ · with blockHeight := 2 }) }
#guard (validateT [wbBadSpv] (mined.resolver .bitcoinRegtest)).map
    (fun v => (v.status.txOrdMap, v.status.warnings))
  == .ok ([(wb1.tx.txid, .mined ⟨.bitcoin, 3, 1700001200⟩)],
      [.invalidSpvProof wb1.bundle.bundleId wb1.tx.txid])

/-! ## Bundle by bundle -/

def input1 : ConsensusInput := (transferOf [wb1]).toConsensusInput
def started : Except ValidationError Validator := Validator.start niaRules input1 cfg
def step1 : Except ValidationError (Validator × Option WitnessTask) := started.bind (·.nextBundle)
-- the walk gives the task of each bundle's witness, then none, again harmlessly
#guard step1.map (·.2) == .ok (some ⟨wb1.bundle.bundleId, wb1.tx.txid, none, .bitcoin⟩)
#guard (step1.bind (·.1.nextBundle)).map (·.2) == .ok none
-- finishing part way or at once gives the pending validation of the whole phase
#guard step1.bind (·.1.finish) == validateDeterministic niaRules input1 cfg
#guard started.bind Validator.finish == validateDeterministic niaRules input1 cfg
-- start refuses another chain net; a bad transition fails at its bundle
#guard (Validator.start niaRules input1 { cfg with chainNet := .bitcoinMainnet }).map (fun _ => ())
  == .error (.invalidConsignment (.contractChainNetMismatch .bitcoinMainnet))
#guard ((Validator.start niaRules (transferOf [badMpc]).toConsensusInput cfg).bind
  (·.nextBundle)).map (·.2) == (validateT [badMpc]).map (fun _ => none)

/-- Phase 1 of the transfer with a safe height below the witness. -/
def pv1 : PendingValidation :=
  (validateDeterministic niaRules input1 { cfg with safeHeight := some 2 }).toOption.get!
def task1 : WitnessTask := pv1.unresolvedWitnesses.head!
def res1 : WitnessResolution :=
  ((pv1.checkResolver (mined.resolver .bitcoinRegtest)).bind task1.resolve).toOption.get!
-- one task per unresolved witness; its resolution
#guard pv1.unresolvedWitnesses == [⟨wb1.bundle.bundleId, wb1.tx.txid, none, .bitcoin⟩]
#guard res1 == ⟨wb1.tx.txid, .mined ⟨.bitcoin, 3, 1700001200⟩, none⟩
-- recorded: unsafe above the safe height, and the task leaves the list
#guard (pv1.resolveWitness res1).2 == .ok .notSafe
#guard (pv1.resolveWitness res1).1.unresolvedWitnesses == []
-- safe at the safe height or without one; unsafe when not mined
#guard ({ pv1 with safeHeight := some 3 }.resolveWitness res1).2 == .ok .safe
#guard ({ pv1 with safeHeight := none }.resolveWitness res1).2 == .ok .safe
#guard (pv1.resolveWitness { res1 with ord := .tentative }).2 == .ok .notSafe
-- an archived answer is refused, and recorded all the same
#guard (pv1.resolveWitness { res1 with ord := .archived }).2
  == .error (.invalidConsignment (.sealNoPubWitness wb1.bundle.bundleId wb1.tx.txid))
#guard (pv1.resolveWitness { res1 with ord := .archived }).1.unresolvedWitnesses == []
-- an answer about a witness the validation does not wait on
#guard (pv1.resolveWitness { res1 with txid := noDbc.tx.txid }).2
  == .error (.unknownWitness noDbc.tx.txid)
-- a checked resolver refuses an answer about another transaction; one on another net is refused
#guard ((pv1.checkResolver (answering noDbc.tx .tentative)).bind task1.resolve)
  == .error (.resolverError (.idMismatch noDbc.tx.txid wb1.tx.txid))
#guard ((pv1.checkResolver (chain.resolver .bitcoinMainnet)).map fun _ => ())
  == .error (.resolverError .wrongChainNet)
-- resolving every witness stops at a failure and keeps the answers recorded before it
def pv2 : PendingValidation := { pv1 with
  witnesses := pv1.witnesses ++ [(⟨Digest.of "lost" []⟩, ⟨wb1.bundle.bundleId, none, none⟩)] }
#guard (pv2.resolveAll (mined.resolver .bitcoinRegtest)).2
  == .error (.invalidConsignment (.sealNoPubWitness wb1.bundle.bundleId ⟨Digest.of "lost" []⟩))
#guard (pv2.resolveAll (mined.resolver .bitcoinRegtest)).1.unresolvedWitnesses.map (·.txid)
  == [⟨Digest.of "lost" []⟩]
-- a pending consignment resolved and finalized is the validated consignment
#guard ((transferOf [wb1]).validatePending true niaRules cfg).bind (fun p =>
    (p.pending.resolveAllOk (mined.resolver .bitcoinRegtest)).map fun pv =>
      ({ p with pending := pv } : PendingConsignment).finalize)
  == (transferOf [wb1]).validate true niaRules (mined.resolver .bitcoinRegtest) cfg

/-! ## Structural bounds -/

def unchecked (c : Consignment) : Except ConsignmentConstraintError Consignment :=
  (UncheckedConsignment.mk c).intoChecked
def refusedBy (c : Consignment) (v : BoundViolation) : Bool :=
  unchecked c == .error (.deserialize v)
-- a consignment within every bound passes unchanged
#guard unchecked (transferOf [wb1]) == .ok (transferOf [wb1])
-- a transition without inputs validates, and the constraint check refuses it, so the
-- consignment where it makes `cyclicGraph` is refused too
def linkTransfer (bundles : List WitnessBundle) : Consignment :=
  { transfer := true, genesis := linkGenesis, bundles }
#guard refusedBy (linkTransfer [noInputsWb]) (.inputs noInputs.id 0)
#guard refusedBy (linkTransfer [noInputsWb, linkMoveWb, noInputsWb, linkMoveWb])
  (.inputs noInputs.id 0)
-- genesis: at most 255 global types, each with a value; no empty assignment type
def withGlobals (n : Nat) : Genesis :=
  { genesis with
    globals := OrdMap.ofList ((List.range n).map fun i => (⟨i.toUInt16⟩, [⟨.amount 1⟩])) }
#guard refusedBy (contractOf (withGlobals 256)) (.globalTypes (withGlobals 256).id 256)
#guard unchecked (contractOf (withGlobals 255)) matches .ok _
def emptyTerms : Genesis := { genesis with globals := genesis.globals.insert gsTerms [] }
#guard refusedBy (contractOf emptyTerms) (.globalValues emptyTerms.id gsTerms 0)
def emptyAssign : Genesis :=
  { genesis with assignments := genesis.assignments.insert osInflation (.fungible []) }
#guard refusedBy (contractOf emptyAssign) (.assignments emptyAssign.id osInflation 0)
-- an identity of 1 to 4 096 printable ASCII characters
def issuedBy (s : String) : Genesis := { genesis with issuer := ⟨s⟩ }
#guard ["", "ssi:\x07", String.ofList (List.replicate 4097 'a')].all fun i =>
  refusedBy (contractOf (issuedBy i)) (.identity (issuedBy i).id)
#guard unchecked (contractOf (issuedBy (String.ofList (List.replicate 4096 'a')))) matches .ok _
-- a bundle with no known transition; MPC and SPV proofs out of their bounds
#guard refusedBy (transferOf [{ wb1 with bundle.knownTransitions := [] }])
  (.knownTransitions wb1.bundle.bundleId 0)
#guard [{ wb1 with anchor.mpcProof.path := List.replicate 33 default },
    { wb1 with anchor.mpcProof.cofactor := 65536 }].all fun w =>
  refusedBy (transferOf [w]) (.mpcProof wb1.tx.txid)
#guard unchecked (transferOf [{ wb1 with anchor.mpcProof.path := List.replicate 32 default }])
  matches .ok _
#guard [some ⟨0, 0, []⟩, some ⟨1, 0, List.replicate 33 default⟩].all fun p =>
  refusedBy (transferOf [{ wb1 with spvProof := p }]) (.spvProof wb1.tx.txid)
-- the first bound broken in decoding order: genesis, then the SPV proof before the anchor
#guard refusedBy
  (transferOf [{ wb1 with spvProof := some ⟨0, 0, []⟩, anchor.mpcProof.cofactor := 65536 }])
  (.spvProof wb1.tx.txid)
#guard refusedBy
  { transferOf [{ wb1 with bundle.knownTransitions := [] }] with genesis := issuedBy "" }
  (.identity (issuedBy "").id)

/-! ## Strict values -/

def png : MediaType := ⟨"image", some "png", none⟩
def att (n : Nat) : Attachment := ⟨png, List.replicate n 7⟩
def termsOf (n : Nat) : StrictValue := .contractTerms ⟨⟨String.ofList (List.replicate n 'a')⟩, none⟩

-- a value must fit the 65 535-byte blob it is stored in: terms take a 2-byte text length and
-- an option tag besides the text
#guard (termsOf 65532).conforms .contractTerms && !(termsOf 65533).conforms .contractTerms
def bigTerms : Genesis :=
  { genesis with globals := genesis.globals.insert gsTerms [⟨termsOf 65533⟩] }
#guard (contractOf bigTerms).validate false niaRules .dumb cfg
  == .error (.invalidConsignment (.schemaInvalidGlobalValue bigTerms.id gsTerms .contractTerms))
-- token data: a full preview leaves no room for the rest
def token (t : TokenData) : Bool := (StrictValue.tokenData t).conforms .tokenData
#guard !token { index := ⟨0⟩, preview := some ⟨png, List.replicate 65535 0⟩ }
-- attachments in ascending key order, each with a 32-byte digest
#guard token { index := ⟨0⟩, attachments := [(0, att 32), (1, att 32)] }
#guard [[(1, att 32), (0, att 32)], [(0, att 32), (0, att 32)], [(0, att 31)]].all fun l =>
  !token { index := ⟨0⟩, attachments := l }
-- a set of reserve proofs never passes the strict-types check, even an empty one
#guard !(StrictValue.burnMeta ⟨[]⟩).conforms .burnMeta
#guard !(StrictValue.issueMeta ⟨[]⟩).conforms .issueMeta
-- a name with a control character fails the strict-types check; StrictDecode, which rgb-lib
-- reads genesis globals with, takes any ASCII character
#guard !(StrictValue.name ⟨"Te\tther"⟩).conforms .name
#guard (StrictValue.name ⟨"Te\tther"⟩).decodes && !(StrictValue.name ⟨"Te℧ther"⟩).decodes
#guard (StrictValue.assetSpec { spec with name := ⟨"Te\tther"⟩ }).decodes
#guard (StrictValue.rejectListLocation (.url ⟨"http://x\n"⟩)).decodes
#guard (StrictValue.tokenData { index := ⟨0⟩, name := some ⟨"Uni\tque"⟩ }).decodes
#guard (StrictValue.attachmentType 0 "a\tb").decodes && !(StrictValue.attachmentType 0 "").decodes
-- StrictDecode reads a set of reserve proofs whose proofs ascend
def proof (b : UInt8) : ProofOfReserves := ⟨utxoA, [b]⟩
#guard (StrictValue.burnMeta ⟨[]⟩).decodes && (StrictValue.issueMeta ⟨[proof 1, proof 2]⟩).decodes
#guard [[proof 2, proof 1], [proof 1, proof 1]].all fun l => !(StrictValue.burnMeta ⟨l⟩).decodes

end Rgb.Examples.NiaValidation
