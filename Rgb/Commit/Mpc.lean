import Rgb.Consensus.Ids

/-!
# Multi-protocol commitments (LNPBP-4)

One witness transaction commits to the bundles of many contracts with a single
32-byte value. Each contract (protocol) gets one leaf of a merkle tree of
`2^depth` leaves, at the position its id takes modulo `2^depth - cofactor`; free
leaves hold entropy. A contract's proof is its leaf position, the cofactor and
the sibling hashes up to the root; the commitment hashes the depth, the cofactor
and the root.

The model reads the position from a 64-bit FNV-1a hash of the id
(`Digest.fingerprint`) in place of the id's 256-bit little-endian value.

A witness keeps a `MerkleBlock`: a cross-section of the tree, concealed subtrees and revealed
leaves, from which the commitment and every revealed leaf's proof follow. A block of a whole
tree knows the entropy of its free leaves; one built from a proof does not. A block can be cut
down to the leaves of chosen contracts, and blocks of one commitment merge.
-/

namespace Rgb.Mpc

/-- Smallest depth a tree is built with by default (`MPC_MINIMAL_DEPTH`). -/
def minimalDepth : Nat := 3
/-- Cofactors tried per depth (`COFACTOR_ATTEMPTS`). -/
def cofactorAttempts : Nat := 500
/-- Largest depth (`u5`). -/
def maxDepth : Nat := 31

/-- Numeric value of a protocol id (model of `le256(id)`). -/
def protocolValue (p : ContractId) : Nat := p.d.fingerprint.toNat

/-- Leaf position of a protocol (`protocol_id_pos`): `id mod max(1, 2^depth - cofactor)`. -/
def protocolIdPos (p : ContractId) (cofactor depth : Nat) : Nat :=
  protocolValue p % max 1 (2 ^ depth - cofactor)

def leafInhabited (p : ContractId) (m : BundleId) : Digest :=
  Digest.of Tag.merkleNode ["\x10", encode p, encode m]

def leafEntropy (entropy : UInt64) (pos : Nat) : Digest :=
  Digest.of Tag.merkleNode ["\x11", encode entropy, encode pos]

/-- Branch node at `level` of a tree of `width` leaves. -/
def node (level width : Nat) (a b : Digest) : Digest :=
  Digest.of Tag.merkleNode ["\x02", encode level, encode width, encode a, encode b]

/-- Root of the `2^h` leaves `xs`, built at `level`. -/
def rootAux (width level : Nat) : (h : Nat) → List Digest → Digest
  | 0, xs => xs.headD default
  | h + 1, xs =>
    node level width (rootAux width (level + 1) h (xs.take (2 ^ h)))
      (rootAux width (level + 1) h (xs.drop (2 ^ h)))

/-- Sibling hashes from the root down to the leaf at `pos`. -/
def pathAux (width level : Nat) : (h : Nat) → List Digest → Nat → List Digest
  | 0, _, _ => []
  | h + 1, xs, pos =>
    if pos < 2 ^ h then
      rootAux width (level + 1) h (xs.drop (2 ^ h)) :: pathAux width (level + 1) h (xs.take (2 ^ h)) pos
    else
      rootAux width (level + 1) h (xs.take (2 ^ h)) :: pathAux width (level + 1) h (xs.drop (2 ^ h)) (pos - 2 ^ h)

/-- The commitment: depth, cofactor and root (`mpc::Commitment`). -/
def commitment (depth cofactor : Nat) (root : Digest) : Digest :=
  Digest.of Tag.mpcCommitment [encode depth, encode cofactor, encode root]

/-- A contract's proof of inclusion (`MerkleProof`): leaf position, cofactor and path;
decoding bounds the path to 31 hashes, which the model does not check. -/
structure MerkleProof where
  pos : Nat
  cofactor : Nat
  path : List Digest
  deriving DecidableEq, Repr, Inhabited

/-- The proof puts the protocol elsewhere than its id says (`InvalidProof`). -/
structure InvalidProof where
  protocolId : ContractId
  expected : Nat
  actual : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Why a tree cannot be built (`mpc::Error`). -/
inductive MpcError where
  | empty
  | tooManyMessages (n : Nat)
  | cantFitInMaxSlots (n : Nat)
  deriving DecidableEq, Repr

/-- The Display text of an MPC error. -/
def MpcError.message : MpcError → String
  | .empty => "can't create commitment for an empty message list and zero tree depth."
  | .tooManyMessages n =>
    s!"number of messages ({n}) for LNPBP-4 commitment which exceeds the protocol limit of 2^16"
  | .cantFitInMaxSlots n => s!"the provided number of messages ({n}) can't fit LNPBP-4 " ++
    "commitment size limits for a given set of protocol ids."

/-- A full commitment tree (`MerkleTree`): one leaf per contract. -/
structure MerkleTree where
  depth : Nat
  cofactor : Nat
  entropy : UInt64
  messages : OrdMap ContractId BundleId
  deriving DecidableEq, Repr, Inhabited

namespace MerkleTree

def posOf (t : MerkleTree) (p : ContractId) : Nat := protocolIdPos p t.cofactor t.depth

def leaves (t : MerkleTree) : List Digest :=
  (List.range (2 ^ t.depth)).map fun pos =>
    match t.messages.toList.find? (fun (p, _) => t.posOf p == pos) with
    | some (p, m) => leafInhabited p m
    | none => leafEntropy t.entropy pos

def root (t : MerkleTree) : Digest := rootAux (2 ^ t.depth) 0 t.depth t.leaves

def commitment (t : MerkleTree) : Digest := Mpc.commitment t.depth t.cofactor t.root

/-- The proof of one contract (`into_merkle_proof`); `none` if it is not in the tree. -/
def proof? (t : MerkleTree) (p : ContractId) : Option MerkleProof :=
  if t.messages.contains p then
    some ⟨t.posOf p, t.cofactor, pathAux (2 ^ t.depth) 0 t.depth t.leaves (t.posOf p)⟩
  else none

/-- Positions are distinct under a cofactor and depth. -/
def fits (messages : OrdMap ContractId BundleId) (cofactor depth : Nat) : Bool :=
  let ps := messages.keys.map fun p => protocolIdPos p cofactor depth
  ps.eraseDups.length == ps.length

/-- Build the smallest tree that places every message (`MerkleTree::try_commit`):
from `minDepth`, try cofactors `0 ..= min(previous width, 500)` at each depth with
enough leaves. -/
def tryCommit (messages : OrdMap ContractId BundleId) (entropy : UInt64)
    (minDepth : Nat := minimalDepth) : Except MpcError MerkleTree := do
  let n := messages.size
  if minDepth == 0 && n == 0 then throw .empty
  let rec go (fuel depth prevWidth : Nat) : Except MpcError MerkleTree :=
    match fuel with
    | 0 => .error (.cantFitInMaxSlots n)
    | fuel + 1 =>
      if depth > maxDepth then .error (.cantFitInMaxSlots n)
      else
        let found := if 2 ^ depth ≥ n then
            (List.range (min prevWidth cofactorAttempts + 1)).find? fun c => fits messages c depth
          else none
        match found with
        | some c => .ok ⟨depth, c, entropy, messages⟩
        | none => go fuel (depth + 1) (2 ^ depth)
  go (maxDepth + 2) minDepth 1

end MerkleTree

/-- A node of a merkle block's cross-section (`TreeNode`): a concealed subtree with its depth
(0 is the root), or a revealed leaf, which sits at the tree's depth. -/
inductive TreeNode where
  | concealed (depth : Nat) (hash : Digest)
  | leaf (protocolId : ContractId) (message : BundleId)
  deriving DecidableEq, Repr, Inhabited

namespace TreeNode

def depthOr (n : TreeNode) (treeDepth : Nat) : Nat :=
  match n with
  | .concealed d _ => d
  | .leaf .. => treeDepth

def isLeaf : TreeNode → Bool
  | .leaf .. => true
  | .concealed .. => false

/-- The node's hash (`to_merkle_node`). -/
def hash : TreeNode → Digest
  | .concealed _ h => h
  | .leaf p m => leafInhabited p m

end TreeNode

/-- What a witness keeps of an MPC tree (`MerkleBlock`): depth, cofactor, a cross-section of
the tree from left to right, and the entropy of the free leaves when it is known. -/
structure MerkleBlock where
  depth : Nat
  cofactor : Nat
  crossSection : List TreeNode
  entropy : Option UInt64 := none
  deriving DecidableEq, Repr, Inhabited

/-- The block does not reveal the contract's leaf (`LeafNotKnown`). -/
structure LeafNotKnown where
  protocolId : ContractId
  deriving DecidableEq, Repr

/-- Why two blocks do not merge (`MergeError`). -/
inductive MergeError where
  | invalidProof (e : InvalidProof)
  /-- Blocks of different commitments (`UnrelatedBlocks`). -/
  | unrelatedBlocks (base merged : Digest)
  deriving DecidableEq, Repr

namespace MerkleBlock

/-- Leaves a node spans. -/
def span (b : MerkleBlock) (n : TreeNode) : Nat := 2 ^ (b.depth - n.depthOr b.depth)

/-- The block of a whole tree (`From<MerkleTree>`): every leaf, free ones concealed. -/
def ofTree (t : MerkleTree) : MerkleBlock :=
  let node (pos : Nat) : TreeNode :=
    match t.messages.toList.find? (fun (p, _) => t.posOf p == pos) with
    | some (p, m) => .leaf p m
    | none => .concealed t.depth (leafEntropy t.entropy pos)
  ⟨t.depth, t.cofactor, (List.range (2 ^ t.depth)).map node, some t.entropy⟩

/-- The block one proof reveals (`MerkleBlock::with`): siblings left of the leaf from the root
down, the leaf, siblings right of it from the leaf up; no entropy. -/
def ofProof (pr : MerkleProof) (p : ContractId) (m : BundleId) : Except InvalidProof MerkleBlock :=
  let d := pr.path.length
  let expected := protocolIdPos p pr.cofactor d
  if expected != pr.pos then .error ⟨p, expected, pr.pos, 2 ^ d⟩
  else
    let step (acc : Nat × Nat × List TreeNode × List TreeNode) (e : Digest × Nat) :=
      let (pos, width, dir, rev) := acc
      let n := TreeNode.concealed (e.2 + 1) e.1
      if pos ≥ width / 2 then (pos - width / 2, width / 2, dir ++ [n], rev)
      else (pos, width / 2, dir, rev ++ [n])
    let (_, _, dir, rev) := pr.path.zipIdx.foldl step (pr.pos, 2 ^ d, [], [])
    .ok ⟨d, pr.cofactor, dir ++ [.leaf p m] ++ rev.reverse, none⟩

/-- First step of `conceal_except`: drop the entropy and conceal every leaf of a contract not
listed. Returns the block, the leaves concealed and the listed contracts not revealed. -/
def concealLeaves (b : MerkleBlock) (protocols : List ContractId) :
    MerkleBlock × Nat × List ContractId :=
  let conceal (n : TreeNode) : TreeNode := match n with
    | .leaf p _ => if protocols.contains p then n else .concealed b.depth n.hash
    | _ => n
  let count := (b.crossSection.filter fun
    | .leaf p _ => !protocols.contains p
    | _ => false).length
  let found := b.crossSection.filterMap fun
    | .leaf p _ => some p
    | _ => none
  let notFound := (OrdSet.ofList protocols).toList.filter (!found.contains ·)
  ({ b with crossSection := b.crossSection.map conceal, entropy := none }, count, notFound)

/-- One pass of `conceal_except` over the cross-section: join two adjacent concealed nodes of
equal depth into their parent when the left one starts at a multiple of the parent's span.
Returns the nodes and the joins. -/
def joinPass (depth : Nat) (cs : List TreeNode) : List TreeNode × Nat := Id.run do
  let mut cs := cs
  let mut joins := 0
  let mut offset := 0
  let mut pos := 0
  for _ in [0:cs.length] do
    match (cs[pos]? : Option TreeNode), (cs[pos + 1]? : Option TreeNode) with
    | none, _ => break
    | some (.concealed d1 h1), some (.concealed d2 h2) =>
      if d1 == d2 then
        let pow := 2 ^ (depth - (d1 - 1))
        if offset % pow != 0 then offset := offset + 2 ^ (depth - d1)
        else
          let parent := TreeNode.concealed (d1 - 1) (node (d1 - 1) (2 ^ depth) h1 h2)
          cs := cs.take pos ++ parent :: cs.drop (pos + 2)
          joins := joins + 1
          offset := offset + pow
      else offset := offset + 2 ^ (depth - d1)
    | some (.concealed d1 _), none => offset := offset + 2 ^ (depth - d1)
    | some (.leaf ..), some (.leaf ..) =>
      offset := offset + 2
      pos := pos + 1
    | some (.concealed d1 _), some (.leaf ..) =>
      offset := offset + 2 ^ (depth - d1) + 1
      pos := pos + 1
    | some (.leaf ..), _ => offset := offset + 1
    pos := pos + 1
  return (cs, joins)

/-- Keep the leaves of `protocols`, conceal the rest and join concealed siblings, dropping the
entropy (`conceal_except`); returns the leaves concealed plus the joins. A listed contract the
block does not reveal is refused, the smallest first; rgb-consensus then keeps the block of
`concealLeaves`. -/
def concealExcept (b : MerkleBlock) (protocols : List ContractId) :
    Except LeafNotKnown (MerkleBlock × Nat) := do
  let (b, count, notFound) := b.concealLeaves protocols
  if let some p := notFound.head? then throw ⟨p⟩
  let mut cs := b.crossSection
  let mut count := count
  for _ in [0:cs.length + 1] do
    let (cs', joins) := joinPass b.depth cs
    cs := cs'
    count := count + joins
    if joins == 0 then break
  return ({ b with crossSection := cs }, count)

/-- Keep only the leaf of `p` (`conceal_other`). -/
def concealOther (b : MerkleBlock) (p : ContractId) : Except LeafNotKnown MerkleBlock :=
  (b.concealExcept [p]).map (·.1)

/-- The root: the one node left when every leaf is concealed (`conceal`). -/
def root (b : MerkleBlock) : Digest :=
  match b.concealExcept [] with
  | .ok (c, _) => (c.crossSection.head?.map TreeNode.hash).getD default
  | .error _ => default

/-- The commitment: depth, cofactor and root (`commit_id` of `MerkleConcealed`). -/
def commitment (b : MerkleBlock) : Digest := Mpc.commitment b.depth b.cofactor b.root

/-- Two blocks of one commitment (`Proof::matches`). -/
def isMatch (a b : MerkleBlock) : Bool := a.commitment == b.commitment

/-- The nodes of `ns` covering `span` leaves, and the rest. -/
def takeSpan (depth : Nat) (span : Nat) : List TreeNode → List TreeNode × List TreeNode
  | [] => ([], [])
  | n :: ns =>
    let w := 2 ^ (depth - n.depthOr depth)
    if w ≥ span then ([n], ns)
    else
      let (taken, rest) := takeSpan depth (span - w) ns
      (n :: taken, rest)

/-- Join two cross-sections of one tree: at equal depth the equal node, or the leaf over the
concealed node; where one node is coarser, the other's nodes covering it. -/
def mergeNodes (depth : Nat) : Nat → List TreeNode → List TreeNode → List TreeNode
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | fuel + 1, n1 :: a, n2 :: b =>
    let d1 := n1.depthOr depth
    let d2 := n2.depthOr depth
    if d1 == d2 then
      let kept := if n1 == n2 || (n1.isLeaf && !n2.isLeaf) then [n1]
        else if n2.isLeaf && !n1.isLeaf then [n2] else []
      kept ++ mergeNodes depth fuel a b
    else if d1 < d2 then
      let (taken, rest) := takeSpan depth (2 ^ (depth - d1)) (n2 :: b)
      taken ++ mergeNodes depth fuel a rest
    else
      let (taken, rest) := takeSpan depth (2 ^ (depth - d2)) (n1 :: a)
      taken ++ mergeNodes depth fuel rest b

/-- Join what two blocks of one commitment reveal (`merge_reveal`); the entropy stays the
base's. Returns the block and the length of its cross-section. -/
def mergeReveal (a b : MerkleBlock) : Except MergeError (MerkleBlock × Nat) :=
  if a.commitment != b.commitment then .error (.unrelatedBlocks a.commitment b.commitment)
  else
    let cs := mergeNodes a.depth (a.crossSection.length + b.crossSection.length + 1)
      a.crossSection b.crossSection
    .ok ({ a with crossSection := cs }, cs.length)

def merge (a b : MerkleBlock) : Except MergeError MerkleBlock := (a.mergeReveal b).map (·.1)

/-- Build the block of a proof and merge it in (`merge_reveal_path`). -/
def mergeRevealPath (b : MerkleBlock) (pr : MerkleProof) (p : ContractId) (m : BundleId) :
    Except MergeError (MerkleBlock × Nat) := do
  let other ← (ofProof pr p m).mapError MergeError.invalidProof
  b.mergeReveal other

/-- The proof of a revealed leaf (`to_merkle_proof`): the concealed hashes left beside it, by
depth, a later one of a depth replacing an earlier one. -/
def toMerkleProof (b : MerkleBlock) (p : ContractId) : Except LeafNotKnown MerkleProof := do
  let c ← b.concealOther p
  let hashes := c.crossSection.filterMap fun
    | .concealed d h => some (d, h)
    | .leaf .. => none
  return ⟨protocolIdPos p b.cofactor b.depth, b.cofactor, (OrdMap.ofList hashes).values⟩

def proof? (b : MerkleBlock) (p : ContractId) : Option MerkleProof := (b.toMerkleProof p).toOption

/-- The revealed messages by contract (`to_known_message_map`). -/
def knownMessages (b : MerkleBlock) : OrdMap ContractId BundleId :=
  OrdMap.ofList (b.crossSection.filterMap fun
    | .leaf p m => some (p, m)
    | .concealed .. => none)

end MerkleBlock

/-- The commitment a proof yields for `(protocol, message)` (`MerkleProof::convolve`): that of
the block it builds. -/
def MerkleProof.convolve (pr : MerkleProof) (p : ContractId) (m : BundleId) :
    Except InvalidProof Digest :=
  (MerkleBlock.ofProof pr p m).map MerkleBlock.commitment

/-- Proofs of one cofactor whose first path hashes are equal (`Proof::matches`). -/
def MerkleProof.isMatch (a b : MerkleProof) : Bool :=
  a.cofactor == b.cofactor && a.path.head? == b.path.head?

end Rgb.Mpc
