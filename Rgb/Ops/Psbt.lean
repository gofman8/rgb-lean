import Rgb.Ops.Consignment
import Rgb.Ops.State

/-!
# RGB data in a PSBT (`rgb-psbt-utils`)

A wallet colors a PSBT through proprietary keys. Globally: the transitions it creates by
opid, for each contract a map from every spent opout to the transition spending it, the
commitment method and a flag asking for the tapret host on change. On an output: MPC
messages, entropy, a minimum tree depth, the MPC commitment and proof, and the host flags and
commitments of opret and tapret, beside the output's taproot fields (BIP-371).

Committing (`rgb_commit`) groups the transitions into one bundle per contract, puts one MPC
message per contract on the host output, builds the MPC tree on the first output of the
method's script kind, commits it there (an `OP_RETURN` script, or a taproot key tweaked with
the tapret leaf), takes the host flag off that output and returns the fascia. Steps that
succeed before a failure keep their changes (`commitState`).

Pushing a transition that spends an opout another transition already spends is a double
spend and is refused; pushing transitions is all or nothing. The entropy and the messages
of an output cannot change once set, nor after its commitment.
-/

namespace Rgb

/-! ## Errors -/

/-- Errors of the MPC keys of an output (`MpcPsbtError`). -/
inductive MpcPsbtError where
  | invalidKeyValue
  | messageMapTooLarge (len max : Nat)
  /-- Never surfaces: a push's callers check for its key first, read this error as a flag or
  map it to another. -/
  | keyAlreadyPresent
  | outputAlreadyHasCommitment
  | mpc (e : Mpc.MpcError)
  | finalized
  deriving DecidableEq, Repr

/-- Errors of the opret keys of an output (`OpretKeyError`); the last four are never raised. -/
inductive OpretKeyError where
  | outputAlreadyHasCommitment
  | opretProhibited
  | nonOpReturnOutput
  | noCommitment
  | invalidCommitment
  | invalidOpReturnScript
  deriving DecidableEq, Repr

/-- Errors of the tapret keys of an output (`TapretKeyError`). -/
inductive TapretKeyError where
  | outputAlreadyHasCommitment
  | tapretProhibited
  /-- Never raised. -/
  | notTaprootOutput
  | noCommitment
  | invalidCommitment
  | tapTreeNonEmpty
  | noInternalKey
  deriving DecidableEq, Repr

/-- Errors of the RGB keys of a PSBT (`RgbPsbtError`). -/
inductive RgbPsbtError where
  | doubleSpend
  /-- A pushed transition does not merge with the copy already present. -/
  | unrelatedTransitions (stored pushed : OpId) (e : MergeRevealError)
  | noContracts
  | noContractConsumers
  | invalidTransitionsNumber (c : ContractId) (n : Nat)
  | invalidInputsNumber (n : Nat)
  /-- Never raised: consumer keys are contract ids. -/
  | invalidContractId
  | invalidOpoutAndOpidsData (msg : String)
  | knownTransitionsInconsistency
  | noCloseMethod
  | invalidCloseMethod
  | noHostOutput (m : DbcMethod)
  /-- Never raised. -/
  | tooManyContracts
  /-- Stored transition data of more than `Bound.u24` bytes. -/
  | tooManyTransitionsInBundle
  /-- A pushed transition whose strict encoding passes `Bound.u24` bytes. -/
  | transitionTooBig (o : OpId)
  /-- Stored transition data that does not decode. -/
  | invalidTransition
  | mpc (e : MpcPsbtError)
  deriving DecidableEq, Repr

/-- Errors of a DBC commit (`DbcPsbtError`); `noHostOutput` and `alreadyPresent` are never
raised. -/
inductive DbcPsbtError where
  | noHostOutput
  | noProperOutput (m : DbcMethod)
  | alreadyPresent
  | txOutputsModifiable
  | mpc (e : MpcPsbtError)
  | tapret (e : TapretKeyError)
  | opret (e : OpretKeyError)
  deriving DecidableEq, Repr

/-- Errors of `rgb_commit` (`CommitError`). -/
inductive CommitError where
  | rgb (e : RgbPsbtError)
  | dbc (e : DbcPsbtError)
  /-- Model only: rgb-psbt-utils panics with this message. -/
  | panic (msg : String)
  deriving DecidableEq, Repr

/-! ## Error texts (Display) -/

def MpcPsbtError.message : MpcPsbtError → String
  | .invalidKeyValue => "the key contains invalid value."
  | .messageMapTooLarge .. => "message map produced from PSBT inputs exceeds maximum size bounds."
  | .keyAlreadyPresent => "key is already present."
  | .outputAlreadyHasCommitment => singleCommitment
  | .mpc e => e.message
  | .finalized => "multi-protocol commitment is already finalized."
where singleCommitment :=
  "output already contains commitment; there must be a single commitment per output."

def OpretKeyError.message : OpretKeyError → String
  | .outputAlreadyHasCommitment => MpcPsbtError.message.singleCommitment
  | .opretProhibited => "the output is not marked to host opret commitments. Please first set " ++
    "PSBT_OUT_OPRET_HOST flag."
  | .nonOpReturnOutput =>
    "the output can't host a commitment since it does not contain OP_RETURN script"
  | .noCommitment => "the output contains no valid opret commitment."
  | .invalidCommitment => "the value of opret commitment has invalid length."
  | .invalidOpReturnScript => "the script format doesn't match requirements for opret commitment."

def TapretKeyError.message : TapretKeyError → String
  | .outputAlreadyHasCommitment => MpcPsbtError.message.singleCommitment
  | .tapretProhibited => "the output is not marked to host tapret commitments. Please first " ++
    "set PSBT_OUT_TAPRET_HOST flag."
  | .notTaprootOutput =>
    "the provided output is not a taproot output and can't host a tapret commitment."
  | .noCommitment => "the output contains no valid tapret commitment."
  | .invalidCommitment => "the value of tapret commitment has invalid length."
  | .tapTreeNonEmpty => "use of taproot script descriptors is not yet supported."
  | .noInternalKey => "taproot output doesn't specify internal key."

/-- `invalidTransition` carries the decoder's error, a model text here. -/
def RgbPsbtError.message : RgbPsbtError → String
  | .doubleSpend => "the opout is already signalled as spent by a different opid"
  | .unrelatedTransitions a b _ => s!"state transition {a} already present in PSBT is not " ++
    s!"related to the state transition {b} which has to be added to RGB"
  | .noContracts => "PSBT contains no contract information"
  | .noContractConsumers => "PSBT contains no contract consumers information"
  | .invalidTransitionsNumber c n =>
    s!"contract {c} listed in the PSBT has an invalid number of known transitions {n}."
  | .invalidInputsNumber n => s!"inputs listed in the PSBT have an invalid number {n}."
  | .invalidContractId => "invalid contract id data."
  | .invalidOpoutAndOpidsData m => s!"invalid opout and opids data: {m}."
  | .knownTransitionsInconsistency => "data inconsistency in bundle's known transitions"
  | .noCloseMethod => "PSBT doesn't provide information about close method."
  | .invalidCloseMethod => "PSBT provides invalid close method information."
  | .noHostOutput m => s!"PSBT doesn't specify an output which can host {m} commitment."
  | .tooManyContracts => "PSBT contains too many contracts."
  | .tooManyTransitionsInBundle => "PSBT contains too many state transitions for a bundle."
  | .transitionTooBig o => s!"the transition with opid {o} is too big."
  | .invalidTransition =>
    "state transition data in PSBT are invalid. Details: data do not decode as the type read"
  | .mpc e => e.message

/-- Why `rgb_embed` fails (`EmbedError`). -/
inductive EmbedError where
  | rgb (e : RgbPsbtError)
  deriving DecidableEq, Repr

/-- The Display text of an embed error: empty, its one variant having no doc comment. -/
def EmbedError.message : EmbedError → String
  | .rgb _ => ""

def DbcPsbtError.message : DbcPsbtError → String
  | .noHostOutput =>
    "the first output valid for a DBC commitment is not marked as a commitment host."
  | .noProperOutput m => s!"the transactions contains no output valid for {m} DBC commitment."
  | .alreadyPresent => "DBC commitment is already present."
  | .txOutputsModifiable => "transaction outputs are marked as modifiable, thus deterministic " ++
    "bitcoin commitment can't be created."
  | .mpc e => e.message
  | .tapret e => e.message
  | .opret e => e.message

def CommitError.message : CommitError → String
  | .rgb e => e.message
  | .dbc e => e.message
  | .panic m => m

/-! ## Keys and outputs -/

/-- A proprietary value: what this library writes, or bytes another tool wrote. -/
inductive PropValue (α : Type) where
  | val (a : α)
  | raw (b : Bytes)
  deriving DecidableEq, Repr

/-- The id that 32 bytes another tool wrote spell. -/
def rawDigest (b : Bytes) : Digest := Digest.of "bytes" [Hex.ofBytes b]

/-- The wire value of a close method (`CloseMethod as u8`). -/
def DbcMethod.byte : DbcMethod → UInt8
  | .opretFirst => 0
  | .tapretFirst => 1

/-- The RGB keys of a PSBT output and its taproot and derivation fields. -/
structure PsbtOutput where
  /-- MPC messages by protocol (`MPC/0x00`). -/
  mpcMessages : OrdMap ContractId (PropValue BundleId) := {}
  /-- `MPC/0x01`: eight bytes, little endian. -/
  mpcEntropy : Option Bytes := none
  /-- `MPC/0x04`: one byte; no setter writes it. -/
  mpcMinTreeDepth : Option Bytes := none
  /-- `MPC/0x10` and `MPC/0x11`. -/
  mpcCommitment : Option Digest := none
  mpcProof : Option Mpc.MerkleBlock := none
  opretHost : Bool := false
  opretCommitment : Option Digest := none
  tapretHost : Bool := false
  tapretCommitment : Option (PropValue TapretCommitment) := none
  tapretProof : Option TapretProof := none
  /-- BIP-371 internal key and tap tree leaves. -/
  tapInternalKey : Option String := none
  tapTree : Option (List TapScript) := none
  /-- BIP-32 derivation paths of the output's keys, taproot ones included. -/
  derivations : List (List UInt32) := []
  deriving DecidableEq, Repr, Inhabited

namespace PsbtOutput

def isHost (o : PsbtOutput) : DbcMethod → Bool
  | .opretFirst => o.opretHost
  | .tapretFirst => o.tapretHost

/-- `mpc_entropy`: eight bytes, else none (no error). -/
def mpcEntropy? (o : PsbtOutput) : Option UInt64 :=
  o.mpcEntropy.bind fun b => if b.length == 8 then some b.leValue.toUInt64 else none

/-- `mpc_min_tree_depth`: one byte, else none. -/
def mpcMinTreeDepth? (o : PsbtOutput) : Option UInt8 :=
  o.mpcMinTreeDepth.bind fun | [d] => some d | _ => none

/-- `set_mpc_entropy`: `false` when this value is already set. -/
def setMpcEntropy (o : PsbtOutput) (e : UInt64) : Except MpcPsbtError (PsbtOutput × Bool) :=
  let v := Bytes.le e.toNat 8
  if o.mpcCommitment.isSome then .error .finalized
  else match o.mpcEntropy with
    | some w => if w != v then .error .invalidKeyValue else .ok (o, false)
    | none => .ok ({ o with mpcEntropy := some v }, true)

/-- `set_mpc_message`: `false` when this message is already set for the protocol. -/
def setMpcMessage (o : PsbtOutput) (c : ContractId) (m : BundleId) :
    Except MpcPsbtError (PsbtOutput × Bool) :=
  if o.mpcCommitment.isSome then .error .finalized
  else match o.mpcMessages.find? c with
    | some w =>
      let same := match w with
        | .val v => v == m
        | .raw b => b.length == 32 && (⟨rawDigest b⟩ : BundleId) == m
      if !same then .error .invalidKeyValue else .ok (o, false)
    | none => .ok ({ o with mpcMessages := o.mpcMessages.insert c (.val m) }, true)

/-- `mpc_message_map`: every message 32 bytes, at most `Bound.u24` of them. -/
def messageMap (o : PsbtOutput) : Except MpcPsbtError (OrdMap ContractId BundleId) := do
  let mut m : OrdMap ContractId BundleId := {}
  for (c, v) in o.mpcMessages.toList do
    match v with
    | .val b => m := m.insert c b
    | .raw b => if b.length == 32 then m := m.insert c ⟨rawDigest b⟩ else throw .invalidKeyValue
  if m.size > Bound.u24 then throw (.messageMapTooLarge m.size Bound.u24)
  return m

/-- `set_opret_host`: `true` when the output already was the host. -/
def setOpretHost (o : PsbtOutput) : PsbtOutput × Bool := ({ o with opretHost := true }, o.opretHost)

/-- `set_tapret_host`: `true` when the output already was the host. -/
def setTapretHost (o : PsbtOutput) : PsbtOutput × Bool :=
  ({ o with tapretHost := true }, o.tapretHost)

/-- `mpc_commit`: the tree of the messages, from the minimum depth (3 by default; rgb-psbt-utils
panics on a byte over 31), with the output's entropy or `fresh`, the one the call draws; that
entropy set, then commitment and proof. Returns the output as the call leaves it. -/
def mpcCommit (o : PsbtOutput) (fresh : UInt64) :
    PsbtOutput × Except CommitError (Digest × Mpc.MerkleBlock) :=
  let err (e : MpcPsbtError) : Except CommitError (Digest × Mpc.MerkleBlock) :=
    .error (.dbc (.mpc e))
  match o.messageMap with
  | .error e => (o, err e)
  | .ok msgs =>
    let depth := (o.mpcMinTreeDepth?.map (·.toNat)).getD Mpc.minimalDepth
    if depth > Mpc.maxDepth then (o, .error (.panic "provided value exceeds Self::MAX")) else
    match Mpc.MerkleTree.tryCommit msgs (o.mpcEntropy?.getD fresh) depth with
    | .error e => (o, err (.mpc e))
    | .ok tree =>
      match o.setMpcEntropy tree.entropy with
      | .error e => (o, err e)
      | .ok (o, _) =>
        if o.mpcCommitment.isSome then (o, err .outputAlreadyHasCommitment) else
        let o := { o with mpcCommitment := some tree.commitment }
        if o.mpcProof.isSome then (o, err .outputAlreadyHasCommitment) else
        ({ o with mpcProof := some (.ofTree tree) }, .ok (tree.commitment, .ofTree tree))

/-- `opret_commit`: on the host only, once; the host flag goes. -/
def opretCommit (o : PsbtOutput) (c : Digest) : Except OpretKeyError PsbtOutput :=
  if !o.opretHost then .error .opretProhibited
  else if o.opretCommitment.isSome then .error .outputAlreadyHasCommitment
  else .ok { o with opretCommitment := some c, opretHost := false }

/-- `tapret_commit`: on the host only, with an empty tap tree, which becomes the tapret leaf
(nonce 0) and stays when a later step fails; then the internal key, the commitment and the
proof; the host flag goes. Returns the output as the call leaves it. -/
def tapretCommit (o : PsbtOutput) (c : Digest) : PsbtOutput × Except TapretKeyError TapretProof :=
  if !o.tapretHost then (o, .error .tapretProhibited)
  else if o.tapTree.isSome then (o, .error .tapTreeNonEmpty)
  else
    let tc : TapretCommitment := ⟨c, 0⟩
    let o := { o with tapTree := some [tc.script] }
    match o.tapInternalKey with
    | none => (o, .error .noInternalKey)
    | some k =>
      let proof : TapretProof := { internalKey := k }
      if o.tapretCommitment.isSome then (o, .error .outputAlreadyHasCommitment) else
      let o := { o with tapretCommitment := some (.val tc) }
      if o.tapretProof.isSome then (o, .error .outputAlreadyHasCommitment) else
      ({ o with tapretProof := some proof, tapretHost := false }, .ok proof)

/-- `tapret_commitment`: absent `noCommitment`; bytes another tool wrote read as the 32-byte
commitment and the nonce, else `invalidCommitment`. -/
def tapretCommitment? (o : PsbtOutput) : Except TapretKeyError TapretCommitment :=
  match o.tapretCommitment with
  | none => .error .noCommitment
  | some (.val c) => .ok c
  | some (.raw b) =>
    if b.length == 33 then .ok ⟨rawDigest (b.take 32), (b.getD 32 0)⟩ else .error .invalidCommitment

end PsbtOutput

/-! ## Terminal derivations -/

/-- A keychain and an index in it (`Terminal`). -/
structure Terminal where
  keychain : UInt8
  index : UInt32
  deriving DecidableEq, Repr, Inhabited

instance : ToString Terminal := ⟨fun t => s!"&{t.keychain}/{t.index}"⟩

/-- Why an integer does not parse (`IntErrorKind`). -/
inductive IntErrorKind where
  | empty
  | invalidDigit
  | posOverflow
  deriving DecidableEq, Repr

/-- `from_str` of an unsigned integer up to `max`: one leading `+`, then decimal digits; the
first bad digit or overflow, left to right, wins. -/
def parseUnsigned (s : String) (max : Nat) : Except IntErrorKind Nat :=
  match s.toList with
  | [] => .error .empty
  | ['+'] | ['-'] => .error .invalidDigit
  | c :: rest =>
    (if c == '+' then rest else c :: rest).foldlM (init := 0) fun acc d =>
      if !d.isDigit then .error .invalidDigit
      else if acc * 10 + (d.toNat - '0'.toNat) > max then .error .posOverflow
      else .ok (acc * 10 + (d.toNat - '0'.toNat))

/-- Why a terminal does not parse (`TerminalParseError`). -/
inductive TerminalParseError where
  | noKeychain
  | invalidTerminal (e : IntErrorKind)
  | invalidComponents (s : String)
  deriving DecidableEq, Repr

/-- The Display text of a terminal parse error; the integer's error is not shown. -/
def TerminalParseError.message : TerminalParseError → String
  | .noKeychain => "terminal derivation path must start with keychain index prefixed with '&'."
  | .invalidTerminal _ => "keychain or index in terminal derivation path is not a number."
  | .invalidComponents s => s!"derivation path '{s}' is not a terminal path - terminal path " ++
    "must contain exactly two components."

namespace Terminal

/-- `Terminal::from_str`: `&<keychain>/<index>`. -/
def parse (s : String) : Except TerminalParseError Terminal :=
  match s.splitOn "/" with
  | [k, i] =>
    if !k.startsWith "&" then .error .noKeychain else
    match parseUnsigned (String.ofList (k.toList.dropWhile (· == '&'))) 255,
      parseUnsigned i Bound.u32 with
    | .error e, _ | _, .error e => .error (.invalidTerminal e)
    | .ok kc, .ok ix => .ok ⟨kc.toUInt8, ix.toUInt32⟩
  | _ => .error (.invalidComponents s)

/-- `from_derivation_path`: the index, then the keychain (a `u8`), popped off the reversed path,
so its first two steps. -/
def ofPath (path : List UInt32) : Option Terminal :=
  match path with
  | i :: k :: _ => if k.toNat ≤ 255 then some ⟨k.toUInt8, i⟩ else none
  | _ => none

end Terminal

/-- `terminal_derivation`: the one terminal of the output's derivations, if exactly one. -/
def PsbtOutput.terminalDerivation (o : PsbtOutput) : Option Terminal :=
  match (o.derivations.filterMap Terminal.ofPath).eraseDups with
  | [t] => some t
  | _ => none

/-! ## The PSBT -/

/-- A PSBT with its RGB data. -/
structure RgbPsbt where
  tx : Tx
  /-- The RGB data of each output by index; an output past the list holds none. -/
  outputs : List PsbtOutput := []
  /-- Transitions by opid (`RGB/0x01`). -/
  transitions : OrdMap OpId (PropValue Transition) := {}
  /-- Per contract, the spent opouts and the transition spending each (`RGB/0x04`). -/
  consumers : OrdMap ContractId (PropValue (OrdMap Opout OpId)) := {}
  /-- Close method (`RGB/0x02`), one byte. -/
  closeMethod : Option Bytes := none
  /-- `RGB/0x03`. -/
  tapretHostOnChange : Bool := false
  /-- Outputs may still change (PSBT global `tx_modifiable`). -/
  modifiable : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `OpoutAndOpids::deserialize`: items of 68 bytes (opout id, type and number little endian,
spending opid); ids read as `rawDigest`. -/
def OpoutAndOpids.deserialize (b : Bytes) : Except RgbPsbtError (OrdMap Opout OpId) :=
  if b.length % 68 != 0 then
    .error (.invalidOpoutAndOpidsData s!"Input data length {b.length} is not a multiple of 68")
  else .ok <| (List.range (b.length / 68)).foldl (init := {}) fun m n =>
    let c := (b.drop (68 * n)).take 68
    let o : Opout := ⟨⟨rawDigest (c.take 32)⟩, ⟨(Bytes.leValue ((c.drop 32).take 2)).toUInt16⟩,
      (Bytes.leValue ((c.drop 34).take 2)).toUInt16⟩
    m.insert o ⟨rawDigest (c.drop 36)⟩

/-- A batch of transitions of several contracts anchored in one transaction (`rgb-ops`
`Batch`): the main one and the extras, which come first. -/
structure Batch where
  main : Transition
  extras : List Transition := []
  deriving DecidableEq, Repr, Inhabited

namespace Batch

def toList (b : Batch) : List Transition := b.extras ++ [b.main]

/-- `set_priority`: every transition gets the nonce. -/
def setPriority (b : Batch) (p : UInt64) : Batch :=
  { main := { b.main with nonce := p }, extras := b.extras.map ({ · with nonce := p }) }

end Batch

namespace RgbPsbt

def output (p : RgbPsbt) (i : Nat) : PsbtOutput := (p.outputs[i]?).getD {}

def setOutput (p : RgbPsbt) (i : Nat) (o : PsbtOutput) : RgbPsbt :=
  { p with outputs := (p.outputs ++ List.replicate (i + 1 - p.outputs.length) default).set i o }

def updateOutput (p : RgbPsbt) (i : Nat) (f : PsbtOutput → PsbtOutput) : RgbPsbt :=
  p.setOutput i (f (p.output i))

/-- Outputs holding an MPC commitment. -/
def committedOutputs (p : RgbPsbt) : List Nat :=
  (List.range p.tx.outputs.length).filter fun i => (p.output i).mpcCommitment.isSome

/-! ### Readers -/

/-- `rgb_contract_ids`. -/
def rgbContractIds (p : RgbPsbt) : List ContractId := p.consumers.keys

/-- `rgb_contract_consumers`: none for a contract without the key. -/
def rgbContractConsumers (p : RgbPsbt) (c : ContractId) :
    Except RgbPsbtError (OrdMap Opout OpId) :=
  match p.consumers.find? c with
  | none => .ok {}
  | some (.val m) => .ok m
  | some (.raw b) => OpoutAndOpids.deserialize b

/-- `rgb_transition`; bytes another tool wrote do not decode as a transition. -/
def rgbTransition (p : RgbPsbt) (o : OpId) : Except RgbPsbtError (Option Transition) :=
  match p.transitions.find? o with
  | none => .ok none
  | some (.val t) => .ok (some t)
  | some (.raw b) =>
    .error (if b.length > Bound.u24 then .tooManyTransitionsInBundle else .invalidTransition)

/-- `rgb_close_method`: one byte, 0 or 1. -/
def rgbCloseMethod (p : RgbPsbt) : Except RgbPsbtError (Option DbcMethod) :=
  match p.closeMethod with
  | none => .ok none
  | some [0] => .ok (some .opretFirst)
  | some [1] => .ok (some .tapretFirst)
  | some _ => .error .invalidCloseMethod

/-! ### Setters -/

/-- `set_rgb_close_method`: a method already set stays. -/
def setRgbCloseMethod (p : RgbPsbt) (m : DbcMethod) : RgbPsbt :=
  if p.closeMethod.isSome then p else { p with closeMethod := some [m.byte] }

def setRgbTapretHostOnChange (p : RgbPsbt) : RgbPsbt := { p with tapretHostOnChange := true }

def setAsUnmodifiable (p : RgbPsbt) : RgbPsbt := { p with modifiable := false }

/-- `set_mpc_entropy` of output `i`. -/
def setMpcEntropy (p : RgbPsbt) (i : Nat) (e : UInt64) : Except MpcPsbtError (RgbPsbt × Bool) :=
  ((p.output i).setMpcEntropy e).map fun (o, b) => (p.setOutput i o, b)

/-- `set_mpc_message` of output `i`. -/
def setMpcMessage (p : RgbPsbt) (i : Nat) (c : ContractId) (m : BundleId) :
    Except MpcPsbtError (RgbPsbt × Bool) :=
  ((p.output i).setMpcMessage c m).map fun (o, b) => (p.setOutput i o, b)

/-- `set_rgb_contract_consumer`: `false` when the opout already has this spender. -/
def setRgbContractConsumer (p : RgbPsbt) (c : ContractId) (o : Opout) (op : OpId) :
    Except RgbPsbtError (RgbPsbt × Bool) := do
  if !p.consumers.contains c then
    return ({ p with consumers := p.consumers.insert c (.val (OrdMap.ofList [(o, op)])) }, true)
  let m ← p.rgbContractConsumers c
  match m.find? o with
  | some e => if e != op then throw .doubleSpend else return (p, false)
  | none => return ({ p with consumers := p.consumers.insert c (.val (m.insert o op)) }, true)

/-- `to_strict_serialized::<U24>` of a transition: it fails exactly when the transition's strict
encoding passes `Bound.u24` bytes (`TransitionTooBig`). -/
def serializeTransition (opid : OpId) (t : Transition) : Except RgbPsbtError Unit :=
  if t.strictLen > Bound.u24 then .error (.transitionTooBig opid) else .ok ()

/-- Add transitions (`push_rgb_transitions`): a transition already present must merge with
the pushed copy, and stays as it is; the merged copy must serialize within `Bound.u24` bytes;
every spent opout gets its spender, and an opout spent by another transition is a double spend.
All or nothing; returns the number added. -/
def pushTransitions (p : RgbPsbt) (ts : List Transition) :
    Except RgbPsbtError (RgbPsbt × Nat) := do
  let mut known : OrdMap OpId Transition := {}
  let mut added : List (OpId × Transition) := []
  let mut cons : OrdMap ContractId (OrdMap Opout OpId) := {}
  for t in ts do
    let opid := t.id
    if !known.contains opid then
      if let some stored ← p.rgbTransition opid then known := known.insert opid stored
    let prev := known.find? opid
    let merged ← match prev with
      | some stored => match t.mergeReveal stored with
        | .ok m => pure m
        | .error e => throw (.unrelatedTransitions stored.id opid e)
      | none => pure t
    serializeTransition opid merged
    let mut cc ← match cons.find? t.contractId with
      | some m => pure m
      | none => p.rgbContractConsumers t.contractId
    for i in t.inputs.toList do
      match cc.find? i with
      | some other => if other != opid then throw .doubleSpend
      | none => cc := cc.insert i opid
    cons := cons.insert t.contractId cc
    if prev.isNone then
      added := added ++ [(opid, t)]
      known := known.insert opid t
  let transitions := added.foldl (fun m (o, t) => m.insert o (.val t)) p.transitions
  let consumers := cons.toList.foldl (fun m (c, cc) => m.insert c (.val cc)) p.consumers
  return ({ p with transitions, consumers }, added.length)

/-- `push_rgb_transition`: `true` when the transition was not there. -/
def pushTransition (p : RgbPsbt) (t : Transition) : Except RgbPsbtError (RgbPsbt × Bool) :=
  (p.pushTransitions [t]).map fun (q, n) => (q, n == 1)

/-- `rgb_embed`: push the transitions of a batch. -/
def rgbEmbed (p : RgbPsbt) (b : Batch) : Except EmbedError RgbPsbt :=
  ((p.pushTransitions b.toList).map (·.1)).mapError .rgb

/-- Flag the first `OP_RETURN` output as opret host, adding one at index 0 when there is none
(`set_opret_host`); `true` when it already was the host. -/
def setOpretHost (p : RgbPsbt) : RgbPsbt × Bool :=
  let (p, i) := match p.tx.outputs.findIdx? (·.script.isOpReturn) with
    | some i => (p, i)
    | none =>
      ({ p with tx := { p.tx with outputs := ⟨0, .opReturn none⟩ :: p.tx.outputs }
                outputs := default :: p.outputs }, 0)
  let (o, was) := (p.output i).setOpretHost
  (p.setOutput i o, was)

/-! ### Bundles -/

/-- `insert_transitions_sorted`: depth first from each transition in `starts`, its parents
among `ts` first in input order; a transition reached again while its parents are visited is
an inconsistency; at most 65 535. -/
def insertTransitionsSorted (ts : OrdMap OpId Transition) (starts : List OpId) :
    Except RgbPsbtError (List KnownTransition) := do
  let rec visit (fuel : Nat) (visiting : List OpId) (opid : OpId)
      (acc : List OpId × List KnownTransition) :
      Except RgbPsbtError (List OpId × List KnownTransition) :=
    match fuel with
    -- unreached: the transitions being visited bound the depth
    | 0 => .ok acc
    | fuel + 1 =>
      if acc.1.contains opid then .ok acc
      else if visiting.contains opid then .error .knownTransitionsInconsistency
      else match ts.find? opid with
        | none => .ok acc
        | some t => do
          let parents := t.inputs.toList.filter (ts.contains ·.op)
          let acc ← parents.foldlM (fun a i => visit fuel (opid :: visiting) i.op a) acc
          if acc.2.length ≥ Bound.u16 then throw (.invalidTransitionsNumber t.contractId ts.size)
          return (opid :: acc.1, acc.2 ++ [⟨opid, t⟩])
  let (_, known) ← starts.foldlM (fun a o => visit (ts.size + 1) [] o a) ([], [])
  return known

/-- One bundle per contract, in contract id order: its consumer map as input map and its known
transitions parents first (`rgb_bundles`), visited from the spenders in input-map order
(rgb-psbt-utils starts from them in hash-map order). -/
def rgbBundles (p : RgbPsbt) : Except RgbPsbtError (List (ContractId × TransitionBundle)) := do
  let mut out : List (ContractId × TransitionBundle) := []
  for c in p.rgbContractIds do
    let cons ← p.rgbContractConsumers c
    if cons.isEmpty then throw .noContractConsumers
    if cons.size > Bound.u16 then throw (.invalidInputsNumber cons.size)
    let opids := cons.values.eraseDups
    let mut ts : OrdMap OpId Transition := {}
    for o in (OrdSet.ofList opids).toList do
      if let some t ← p.rgbTransition o then ts := ts.insert o t
    let known ← insertTransitionsSorted ts (opids.filter ts.contains)
    if known.isEmpty then throw (.invalidTransitionsNumber c ts.size)
    out := out ++ [(c, { inputMap := cons, knownTransitions := known })]
  return out

/-! ### Commit -/

/-- A PSBT call that keeps the changes made before it fails. -/
abbrev PsbtM := ExceptT CommitError (StateM RgbPsbt)

def liftRgb {α : Type} : Except RgbPsbtError α → PsbtM α
  | .ok a => pure a
  | .error e => throw (.rgb e)

/-- `rgb_bundles_to_mpc`: bundles, close method, the first output flagged as its host, a
message per contract there, at least one contract. -/
def bundlesToMpc : PsbtM (List (ContractId × TransitionBundle)) := do
  let p ← get
  let bs ← liftRgb p.rgbBundles
  let some m ← liftRgb p.rgbCloseMethod | throw (.rgb .noCloseMethod)
  let some h := (List.range p.tx.outputs.length).find? fun i => (p.output i).isHost m
    | throw (.rgb (.noHostOutput m))
  for (c, b) in bs do
    match (← get).setMpcMessage h c b.bundleId with
    | .ok (q, _) => set q
    | .error e => throw (.rgb (.mpc e))
  if bs.isEmpty then throw (.rgb .noContracts)
  return bs

/-- `dbc_commit`: outputs that cannot change, the first output of the method's script kind,
its MPC commitment, then the opret or tapret commitment and its script. -/
def dbcCommit (m : DbcMethod) (fresh : UInt64) : PsbtM (Mpc.MerkleBlock × DbcProof) := do
  let p ← get
  if p.modifiable then throw (.dbc .txOutputsModifiable)
  let ofKind (s : Script) : Bool := if m == .tapretFirst then s.isTaproot else s.isOpReturn
  let some i := p.tx.outputs.findIdx? (ofKind ·.script) | throw (.dbc (.noProperOutput m))
  let (o, r) := (p.output i).mpcCommit fresh
  set (p.setOutput i o)
  let (c, block) ← match r with
    | .ok a => pure a
    | .error e => throw e
  let value := (p.tx.outputs[i]?.map (·.value)).getD 0
  match m with
  | .opretFirst =>
    match o.opretCommit c with
    | .error e => throw (.dbc (.opret e))
    | .ok o =>
      let q := (← get).setOutput i o
      set { q with tx := { q.tx with outputs := q.tx.outputs.set i ⟨value, .opReturn (some c)⟩ } }
      return (block, .opret)
  | .tapretFirst =>
    let (o, r) := o.tapretCommit c
    modify (·.setOutput i o)
    match r with
    | .error e => throw (.dbc (.tapret e))
    | .ok proof =>
      let q ← get
      let script := tapretScript proof.internalKey c
      set { q with tx := { q.tx with outputs := q.tx.outputs.set i ⟨value, script⟩ } }
      return (block, .tapret proof)

/-- `rgb_commit`, as a step that keeps the changes made before a failure. -/
def commitM (fresh : UInt64) : PsbtM Fascia := do
  let bs ← bundlesToMpc
  let some m ← liftRgb (← get).rgbCloseMethod | throw (.rgb .noCloseMethod)
  let (block, proof) ← dbcCommit m fresh
  return ⟨⟨(← get).tx, block, proof, none⟩, OrdMap.ofList bs⟩

/-- The outcome of `rgb_commit` and the PSBT the call leaves, on failure too; `fresh` is the
entropy the MPC tree takes when its output has none. -/
def commitState (p : RgbPsbt) (fresh : UInt64 := 0) : Except CommitError Fascia × RgbPsbt :=
  (commitM fresh).run.run p

/-- `rgb_commit`: the committed PSBT and its fascia. -/
def commit (p : RgbPsbt) (fresh : UInt64 := 0) : Except CommitError (RgbPsbt × Fascia) :=
  match p.commitState fresh with
  | (.ok f, q) => .ok (q, f)
  | (.error e, _) => .error e

end RgbPsbt

end Rgb
