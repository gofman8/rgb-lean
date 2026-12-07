import Rgb.Commit.Mpc
import Rgb.Bitcoin.Merkle

/-!
# Deterministic Bitcoin commitments, anchors and SPV proofs

The witness transaction carries the MPC commitment in exactly one place: its
first output that is `OP_RETURN` or taproot. A DBC proof verifies only when that
output is of the kind of its method, so a transaction with outputs of both kinds
cannot host two commitments.
* **Opret**: the output script is `OP_RETURN <32-byte commitment>`.
* **Tapret**: the taproot output key is the internal key tweaked with a script
  tree whose commitment leaf holds the commitment; the proof gives the internal
  key and the partner node of that leaf.

An anchor is the MPC proof of the contract plus the DBC proof. An SPV proof
shows the witness transaction is in a block at a height.
-/

namespace Rgb

/-- Commitment method (`dbc::Method`, `CloseMethod`). -/
inductive DbcMethod where
  | opretFirst
  | tapretFirst
  deriving DecidableEq, Repr, Inhabited

instance : ToString DbcMethod := ⟨fun | .opretFirst => "opret1st" | .tapretFirst => "tapret1st"⟩

/-- Tapscript of a tap leaf, as far as tapret reads it. -/
inductive TapScript where
  /-- The tapret commitment leaf: 29 `OP_RESERVED`, `OP_RETURN`, 33 pushed bytes. -/
  | tapret (commitment : Digest) (nonce : UInt8)
  | other (s : String)
  deriving DecidableEq, Repr, Inhabited

def TapScript.leafHash : TapScript → Digest
  | .tapret c n => Digest.of Tag.tapLeaf ["tapret", encode c, encode n]
  | .other s => Digest.of Tag.tapLeaf ["script", encode s]

/-- The number the model reads a tap node hash as: its fingerprint through the `fmix64`
finalizer of MurmurHash3, so a change anywhere in the digest, a nonce included, moves it. -/
def tapNodeKey (d : Digest) : UInt64 :=
  let h := d.fingerprint
  let h := (h ^^^ (h >>> 33)) * 0xff51afd7ed558ccd
  let h := (h ^^^ (h >>> 33)) * 0xc4ceb9fe1a85ec53
  h ^^^ (h >>> 33)

/-- Consensus order of tap node hashes (their bytes compared in order): by `tapNodeKey`, then
by the digests. -/
def tapNodeLe (a b : Digest) : Bool :=
  match compare (tapNodeKey a) (tapNodeKey b) with
  | .lt => true
  | .gt => false
  | .eq => compare a b != .gt

/-- BIP-341 branch: the two child hashes are sorted. -/
def tapBranch (a b : Digest) : Digest :=
  if tapNodeLe a b then Digest.of Tag.tapBranch [encode a, encode b]
  else Digest.of Tag.tapBranch [encode b, encode a]

/-- Taproot output key of an internal key and an optional script tree root. -/
def tapTweak (internalKey : String) (root : Option Digest) : Digest :=
  Digest.of Tag.tapTweak [encode internalKey, encode root]

/-- The sibling of the tapret leaf (`TapretNodePartner`). -/
inductive TapretNodePartner where
  | leftNode (h : Digest)
  | rightLeaf (s : TapScript)
  | rightBranch (left right : Digest)
  deriving DecidableEq, Repr, Inhabited

namespace TapretNodePartner

def nodeHash : TapretNodePartner → Digest
  | .leftNode h => h
  | .rightLeaf s => s.leafHash
  | .rightBranch l r => tapBranch l r

/-- The partner is not itself a tapret commitment (`check_no_commitment`). -/
def noCommitment : TapretNodePartner → Bool
  | .rightLeaf (.tapret _ _) => false
  | _ => true

/-- The partner is on its side of the commitment leaf in consensus order (`check_ordering`):
a left node at or before the leaf, a right leaf or branch at or after it. -/
def ordered (p : TapretNodePartner) (leaf : Digest) : Bool :=
  match p with
  | .leftNode h => tapNodeLe h leaf
  | .rightLeaf s => tapNodeLe leaf s.leafHash
  | .rightBranch l r => tapNodeLe leaf (tapBranch l r)

end TapretNodePartner

/-- Tapret proof: internal key, partner node and nonce (`TapretProof`). -/
structure TapretProof where
  internalKey : String
  partner : Option TapretNodePartner := none
  nonce : UInt8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- The proof per method (`DbcProof`); an opret proof carries no data. -/
inductive DbcProof where
  | tapret (p : TapretProof)
  | opret
  deriving DecidableEq, Repr, Inhabited

def DbcProof.method : DbcProof → DbcMethod
  | .tapret _ => .tapretFirst
  | .opret => .opretFirst

/-- DBC verification failures (`DbcError`). -/
inductive DbcError where
  | noDbcOutput
  /-- The kind of the first `OP_RETURN` or taproot output, which is not the proof's. -/
  | methodMismatch (m : DbcMethod)
  | noOpretOutput
  | invalidOpretScript
  | commitmentMismatch
  | unrestorableProof
  | proofMismatch
  | impossibleMessage
  | invalidProof
  deriving DecidableEq, Repr

/-- How rgb-consensus displays a DBC verification failure. -/
def DbcError.text : DbcError → String
  | .noDbcOutput => "transaction has no taproot or OP_RETURN output."
  | .methodMismatch m => "first taproot or OP_RETURN output of the transaction can only host a " ++
      s!"{m} commitment, which doesn't match the method of the proof."
  | .noOpretOutput => "transaction doesn't contain OP_RETURN output."
  | .invalidOpretScript =>
    "first OP_RETURN output inside the transaction already contains some data."
  | .commitmentMismatch => "commitment doesn't match the message."
  | .unrestorableProof => "the proof is invalid and the commitment can't be verified since the " ++
      "original container can't be restored from it."
  | .proofMismatch => "the proof does not match to the proof generated for the same message " ++
      "during the verification."
  | .impossibleMessage => "the message is invalid since a valid commitment to it can't be created."
  | .invalidProof => "the proof is invalid and the commitment can't be verified."

instance : ToString DbcError := ⟨DbcError.text⟩

/-- Output key a tapret proof yields for `commitment` (`convolve_commit`). -/
def TapretProof.outputKey (p : TapretProof) (commitment : Digest) : Except DbcError Digest :=
  let leaf := (TapScript.tapret commitment p.nonce).leafHash
  match p.partner with
  | none => .ok (tapTweak p.internalKey (some leaf))
  | some n =>
    if !n.noCommitment then .error .impossibleMessage
    else if !n.ordered leaf then .error .impossibleMessage
    else .ok (tapTweak p.internalKey (some (tapBranch leaf n.nodeHash)))

/-- Index of the output that carries the commitment: the first `OP_RETURN` or
taproot output, with its method. -/
def dbcOutput? (tx : Tx) : Option (Nat × DbcMethod) :=
  (tx.outputs.zipIdx.find? fun (o, _) => o.script.isOpReturn || o.script.isTaproot).map
    fun (o, i) => (i, if o.script.isOpReturn then .opretFirst else .tapretFirst)

/-- The first `OP_RETURN` or taproot output is of the method's kind (`Method::verify_output`). -/
def DbcMethod.verifyOutput (m : DbcMethod) (tx : Tx) : Except DbcError Unit :=
  match dbcOutput? tx with
  | none => .error .noDbcOutput
  | some (_, k) => if k != m then .error (.methodMismatch k) else .ok ()

/-- Verify a DBC proof against the witness transaction (`DbcProof::verify`): the output rule,
then the commitment in the first output of the method's kind. -/
def DbcProof.verify (proof : DbcProof) (commitment : Digest) (tx : Tx) : Except DbcError Unit := do
  proof.method.verifyOutput tx
  match proof with
  | .opret =>
    match tx.outputs.find? (·.script.isOpReturn) with
    | none => .error .noOpretOutput
    | some o => match o.script with
      | .opReturn (some c) => if c == commitment then .ok () else .error .commitmentMismatch
      | _ => .error .invalidOpretScript
  | .tapret p =>
    match tx.outputs.find? (·.script.isTaproot) with
    | none => .error .impossibleMessage
    | some o => do
      let q ← p.outputKey commitment
      if o.script == .p2tr q then .ok () else .error .commitmentMismatch

/-- Anchor of a bundle: MPC proof plus DBC proof (`Anchor<DbcProof>`). -/
structure Anchor where
  mpcProof : Mpc.MerkleProof
  dbcProof : DbcProof
  deriving DecidableEq, Repr, Inhabited

/-! ## Building commitments (wallet side) -/

/-- Put an opret commitment into the first `OP_RETURN` output, adding one at
index 0 when there is none (`set_opret_host` + `set_opret_commitment`). -/
def Tx.withOpretCommitment (tx : Tx) (commitment : Digest) : Tx :=
  match tx.outputs.findIdx? (·.script.isOpReturn) with
  | some i => { tx with outputs := tx.outputs.set i ⟨(tx.outputs[i]?.map (·.value)).getD 0, .opReturn (some commitment)⟩ }
  | none => { tx with outputs := ⟨0, .opReturn (some commitment)⟩ :: tx.outputs }

/-- A tapret commitment: the MPC commitment and the nonce of its leaf (`TapretCommitment`). -/
structure TapretCommitment where
  mpc : Digest
  nonce : UInt8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Its leaf script (`TapretCommitment::commit`). -/
def TapretCommitment.script (c : TapretCommitment) : TapScript := .tapret c.mpc c.nonce

/-- A tapret output script committing to `commitment` with no other scripts. -/
def tapretScript (internalKey : String) (commitment : Digest) (nonce : UInt8 := 0) : Script :=
  .p2tr (tapTweak internalKey (some (TapScript.tapret commitment nonce).leafHash))

/-! ## SPV proofs -/

/-- Inclusion of a transaction in the block at a height (`SpvProof`): position and sibling
hashes. Decoding bounds the hashes to 32 and the height to at least 1; the model does not. -/
structure SpvProof where
  blockHeight : Nat
  pos : Nat
  merkle : List Digest
  deriving DecidableEq, Repr, Inhabited

/-- Why an SPV proof fails (`SpvValidationError`). -/
inductive SpvValidationError where
  | positionOutOfBounds
  | merkleRootMismatch
  /-- The path goes through a node whose 64 bytes decode as a transaction. -/
  | innerNodeIsTransaction
  deriving DecidableEq, Repr

/-- Check the proof against the header (`SpvProof::validate`): no node on the path may be a
transaction, which would let a proof reach one level below a mined 64-byte transaction; the
position must be fully consumed by the path, and the computed root must be the header's. -/
def SpvProof.validate (p : SpvProof) (txid : Txid) (header : BlockHeader) :
    Except SpvValidationError Unit := do
  let mut hash := txid.d
  let mut pos := p.pos
  for sib in p.merkle do
    let (l, r) := if pos % 2 == 0 then (hash, sib) else (sib, hash)
    if (txOfNode? l r).isSome then throw .innerNodeIsTransaction
    hash := merkleParent l r
    pos := pos / 2
  if pos != 0 then throw .positionOutOfBounds
  if hash != header.merkleRoot then throw .merkleRootMismatch

/-- The mined position an SPV proof shows (`verified_pos`); `none` when the block
time is before the first block of the layer 1. -/
def SpvProof.verifiedPos (p : SpvProof) (txid : Txid) (header : BlockHeader) (l : Layer1) :
    Except SpvValidationError (Option WitnessPos) := do
  p.validate txid header
  return WitnessPos.ofLayer l p.blockHeight header.time

/-- The SPV proof of a mined transaction of the simulated chain. -/
def Chain.spvProof? (c : Chain) (t : Txid) : Option SpvProof :=
  (c.merkleProof? t).map fun (h, pos, branch) => ⟨h, pos, branch⟩

end Rgb
