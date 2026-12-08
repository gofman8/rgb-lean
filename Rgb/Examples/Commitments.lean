import Rgb.Commit.Dbc

/-!
# Commitment scenarios

Multi-protocol commitments and the merkle blocks witnesses keep, opret and tapret
anchoring (tapret partners on either side), the output rule, and SPV proofs, one through
a 64-byte transaction.
-/

namespace Rgb.Examples.CommitScenario

open Rgb Rgb.Mpc

def cid (n : Nat) : ContractId := ⟨Digest.of "contract" [encode n]⟩
def bid (n : Nat) : BundleId := ⟨Digest.of Tag.bundle [encode n]⟩

def messages : OrdMap ContractId BundleId := OrdMap.ofList ((List.range 5).map fun i => (cid i, bid i))
def tree : MerkleTree := (MerkleTree.tryCommit messages 42).toOption.get!

-- the tree has at least the minimal depth, room for every contract, and distinct positions
#guard tree.depth ≥ minimalDepth && 2 ^ tree.depth ≥ 5
#guard MerkleTree.fits messages tree.cofactor tree.depth
-- every contract's proof yields the tree commitment
#guard (List.range 5).all fun i =>
  ((tree.proof? (cid i)).map fun pr => pr.convolve (cid i) (bid i)) == some (.ok tree.commitment)
-- a proof of contract 0 does not commit to another bundle
#guard ((tree.proof? (cid 0)).map fun pr => pr.convolve (cid 0) (bid 1) == .ok tree.commitment) == some false
-- a proof claiming another position is refused
#guard ((tree.proof? (cid 0)).map fun pr =>
  ({ pr with pos := pr.pos + 1 }.convolve (cid 0) (bid 0)) matches .error _) == some true
-- an empty tree needs a positive minimal depth
#guard (MerkleTree.tryCommit {} 1 0) == .error .empty

def c : Digest := tree.commitment
def spend : TxIn := ⟨⟨⟨Digest.of Tag.txid ["coin"]⟩, 0⟩, 0xFFFFFFFD⟩
def payTx : Tx := { inputs := [spend], outputs := [⟨1000, .p2wpkh "bob"⟩, ⟨0, .opReturn none⟩] }
def committed : Tx := payTx.withOpretCommitment c

-- opret: the first OP_RETURN output carries the commitment
#guard DbcProof.opret.verify c committed == .ok ()
#guard dbcOutput? committed == some (1, .opretFirst)
#guard DbcProof.opret.verify c payTx == .error .invalidOpretScript
#guard DbcProof.opret.verify (bid 9).d committed == .error .commitmentMismatch
-- a transaction with no OP_RETURN output gets one at index 0
#guard (({ payTx with outputs := [⟨1000, .p2wpkh "bob"⟩] } : Tx).withOpretCommitment c).outputs.head?
  == some ⟨0, .opReturn (some c)⟩

-- tapret: the first taproot output key commits through the tapret leaf
def tapTx : Tx := { inputs := [spend], outputs := [⟨1000, tapretScript "ikey" c⟩] }
#guard (DbcProof.tapret { internalKey := "ikey" }).verify c tapTx == .ok ()
#guard (DbcProof.tapret { internalKey := "other" }).verify c tapTx == .error .commitmentMismatch
-- a tapret proof does not verify where the first output of either kind is an OP_RETURN one
#guard (DbcProof.tapret { internalKey := "ikey" }).verify c committed
  == .error (.methodMismatch .opretFirst)
-- a partner that is itself a tapret leaf is refused
#guard (DbcProof.tapret { internalKey := "ikey", partner := some (.rightLeaf (.tapret c 1)) }).verify c tapTx
  == .error .impossibleMessage

-- the output rule: a proof verifies only when the first OP_RETURN or taproot output is of the
-- kind of its method, so a transaction with both kinds cannot host two commitments
def ikeyProof : DbcProof := .tapret { internalKey := "ikey" }
def txWith (outs : List TxOut) : Tx := { inputs := [], outputs := outs }
def otherOut : TxOut := ⟨0, .p2wpkh "other"⟩
def opretOut : TxOut := ⟨0, .opReturn none⟩
def p2trOut : TxOut := ⟨0, .p2tr (tapTweak "ikey" none)⟩
/-- `tx` with its first taproot output committing to `c` through key `ikey` (`convolve_commit`). -/
def withTapret (tx : Tx) : Tx :=
  match tx.outputs.findIdx? (·.script.isTaproot) with
  | some i => { tx with outputs := tx.outputs.set i ⟨0, tapretScript "ikey" c⟩ }
  | none => tx
#guard [DbcProof.opret, ikeyProof].all (·.verify c (txWith [otherOut]) == .error .noDbcOutput)
#guard [true, false].all fun opretFirst =>
  let tx := txWith (otherOut :: if opretFirst then [opretOut, p2trOut] else [p2trOut, opretOut])
  let opretRes := DbcProof.opret.verify c (tx.withOpretCommitment c)
  let tapretRes := ikeyProof.verify c (withTapret tx)
  if opretFirst then opretRes == .ok () && tapretRes == .error (.methodMismatch .opretFirst)
  else opretRes == .error (.methodMismatch .tapretFirst) && tapretRes == .ok ()

/-- The partner is on its side of the commitment leaf with nonce `n`. -/
def inOrder (p : TapretNodePartner) (n : UInt8) : Bool :=
  ({ internalKey := "ikey", partner := some p, nonce := n } : TapretProof).outputKey c matches .ok _
def nonces : List UInt8 := (List.range 16).map (·.toUInt8)
def script : TapScript := .other "OP_TRUE"
def branch : TapretNodePartner :=
  .rightBranch (TapScript.other "a").leafHash (TapScript.other "b").leafHash

-- the nonce moves the commitment leaf: every kind of partner is in order for some nonces only
#guard [.leftNode script.leafHash, .rightLeaf script, branch].all fun p =>
  nonces.any (inOrder p) && nonces.any (!inOrder p ·)
-- a node goes on exactly one side of the leaf
#guard nonces.all fun n => inOrder (.leftNode script.leafHash) n != inOrder (.rightLeaf script) n
-- a key committing through a right leaf partner verifies with a nonce that keeps it in order
def rightNonce : UInt8 := (nonces.find? (inOrder (.rightLeaf script))).getD 0
def rightProof : TapretProof :=
  { internalKey := "ikey", partner := some (.rightLeaf script), nonce := rightNonce }
def rightTx : Tx := { inputs := [spend], outputs := [⟨1000, .p2tr (tapTweak "ikey"
  (some (tapBranch (TapScript.tapret c rightNonce).leafHash script.leafHash)))⟩] }
#guard (DbcProof.tapret rightProof).verify c rightTx == .ok ()
#guard nonces.all fun n => inOrder (.rightLeaf script) n ||
  (DbcProof.tapret { rightProof with nonce := n }).verify c rightTx == .error .impossibleMessage

-- a witness keeps a merkle block: the one of a whole tree reveals every leaf and the entropy
def block : MerkleBlock := .ofTree tree
#guard block.commitment == c && block.entropy == some 42 && block.knownMessages == messages
#guard block.crossSection.length == 2 ^ tree.depth
#guard (List.range 5).all fun i => block.proof? (cid i) == tree.proof? (cid i)
-- the block of one proof has the same commitment and no entropy; a merge keeps the base's
def proof0 : MerkleProof := (tree.proof? (cid 0)).getD default
def block0 : MerkleBlock := (MerkleBlock.ofProof proof0 (cid 0) (bid 0)).toOption.getD default
#guard (block0.commitment, block0.entropy, block0.knownMessages.size) == (c, none, 1)
#guard block0.crossSection.length == tree.depth + 1
#guard (block0.merge block).map (fun b => (b.entropy, b.knownMessages.size)) == .ok (none, 5)
#guard (block.merge block0).map (·.entropy) == .ok (some 42)
#guard block0.isMatch block && block.proof? (cid 1) != none && block0.proof? (cid 1) == none
-- blocks of different commitments do not merge; a proof of another position builds none
def other : MerkleBlock := { block0 with cofactor := block0.cofactor + 1 }
#guard block.merge other == .error (.unrelatedBlocks c other.commitment) && !block.isMatch other
#guard (MerkleBlock.ofProof { proof0 with pos := proof0.pos + 1 } (cid 0) (bid 0)) matches .error _

-- concealing all but one contract keeps its proof and the commitment, and drops the entropy;
-- the count is the leaves concealed and the siblings joined
def only0 : MerkleBlock := ((block.concealOther (cid 0)).toOption.getD default)
#guard (only0.commitment, only0.entropy, only0.knownMessages.toList) == (c, none, [(cid 0, bid 0)])
#guard only0.proof? (cid 0) == tree.proof? (cid 0) && only0.proof? (cid 1) == none
#guard only0.crossSection.length == tree.depth + 1
#guard (block.concealExcept [cid 0]).map (·.2) == .ok (4 + (2 ^ tree.depth - 1 - tree.depth))
-- two contracts stay revealed; with none, one root node is left
#guard (block.concealExcept [cid 3, cid 1]).map (·.1.knownMessages.keys) == .ok [cid 1, cid 3]
#guard (block.concealExcept []).map (·.1.crossSection.length) == .ok 1
-- a contract the block does not reveal is refused, the smallest first
#guard (only0.concealOther (cid 2)).map (·.crossSection) == .error ⟨cid 2⟩
#guard (block.concealExcept [cid 7, cid 0, cid 6]).map (·.2)
  == .error ⟨if compare (cid 6) (cid 7) == .lt then cid 6 else cid 7⟩
#guard block0.toMerkleProof (cid 1) == .error ⟨cid 1⟩
-- a proof merged into a concealed block reveals its leaf again (`merge_reveal_path`)
def proof1 : MerkleProof := (tree.proof? (cid 1)).getD default
#guard ((only0.mergeRevealPath proof1 (cid 1) (bid 1)).map fun (b, n) =>
  (b.knownMessages.keys, b.proof? (cid 1) == some proof1, n == b.crossSection.length))
  == .ok ([cid 0, cid 1], true, true)
#guard (only0.mergeRevealPath { proof1 with pos := proof1.pos + 1 } (cid 1) (bid 1)) matches
  .error (.invalidProof _)
-- proofs match on their cofactor and first path hash only
#guard proof0.isMatch proof1 == (proof0.path.head? == proof1.path.head?)
#guard proof0.isMatch { proof0 with pos := proof0.pos + 1 }
  && !proof0.isMatch { proof0 with cofactor := 9 }

-- SPV: a mined transaction's proof validates against its block header
def chain : Chain := (({} : Chain).fund (.p2wpkh "a") 5000).1
def fundTxid : Txid := chain.blocks.head!.txs.head!.txid
#guard ((chain.spvProof? fundTxid).bind fun p => (chain.header? p.blockHeight).map fun h =>
  p.validate fundTxid h) == some (.ok ())
#guard ((chain.spvProof? fundTxid).bind fun p => (chain.header? p.blockHeight).map fun h =>
  ({ p with pos := 4 } : SpvProof).validate fundTxid h) == some (.error .positionOutOfBounds)

-- a block of four transactions, the last one of 64 bytes, and its SPV proof
def tx64 : Tx := { inputs := [spend], outputs := [⟨0, .other "4-byte script"⟩] }
def txAt (i : Nat) : Tx := { inputs := [], outputs := [⟨i.toUInt64, .opReturn none⟩] }
def leaves4 : List Digest := ((List.range 3).map fun i => (txAt i).txid.d) ++ [tx64.txid.d]
def header4 : BlockHeader := ⟨1, merkleRoot leaves4, 0⟩
def proof64 : SpvProof := ⟨1, 3, merkleBranch leaves4 3⟩
#guard proof64.validate tx64.txid header4 == .ok ()
-- a node made of its halves has its id, so a path one level below it reaches the root as a leaf
-- of either half would; the proof is refused at that node
#guard merkleParent tx64.halves.1 tx64.halves.2 == tx64.txid.d
#guard [(7, tx64.halves.1, tx64.halves.2), (6, tx64.halves.2, tx64.halves.1)].all
  fun (pos, sibling, fake) =>
    let merkle := sibling :: proof64.merkle
    rootFromBranch fake pos merkle == header4.merkleRoot &&
    ({ proof64 with pos, merkle } : SpvProof).validate ⟨fake⟩ header4
      == .error .innerNodeIsTransaction

end Rgb.Examples.CommitScenario
