import Rgb.Bitcoin.Merkle

/-!
# Witness resolvers

How validation and the stash learn the status of a witness transaction from
layer 1 (`ResolveWitness`). Resolvers apply no confirmation threshold: `mined`
means "in the indexer's best chain"; depth policy belongs to the caller.
-/

namespace Rgb

/-- What a resolver knows about a witness (`WitnessStatus`). -/
inductive WitnessStatus where
  /-- Not found. Counts as archived. -/
  | unresolved
  | resolved (tx : Tx) (ord : WitnessOrd)
  deriving Repr, Inhabited

def WitnessStatus.witnessOrd : WitnessStatus → WitnessOrd
  | .unresolved => .archived
  | .resolved _ o => o

/-- Resolver failures (`WitnessResolverError`). -/
inductive WitnessResolverError where
  | idMismatch (actual expected : Txid)
  | resolverIssue (txid : Option Txid) (msg : String)
  | invalidResolverData
  | wrongChainNet
  | notSupported
  deriving DecidableEq, Repr

/-- `ResolverIssue`'s Display text, the txid's text in its `Option`'s `Debug`. -/
def resolverIssueText (txid : Option String) (m : String) : String :=
  let t := txid.elim "None" (s!"Some({·})")
  s!"unable to retrieve information from the resolver (TXID: {t}), {m}"

/-- The Display text of a resolver error. -/
def WitnessResolverError.message : WitnessResolverError → String
  | .idMismatch a e => s!"actual witness id {a} doesn't match expected id {e}."
  | .resolverIssue t m => resolverIssueText (t.map toString) m
  | .invalidResolverData => "resolver returned invalid data"
  | .wrongChainNet => "resolver is for another chain-network pair"
  | .notSupported => "operation is not supported by this resolver"

/-- A layer-1 resolver (`ResolveWitness` + `ResolveSpvProof`). -/
structure Resolver where
  resolveWitness : Txid → Except WitnessResolverError WitnessStatus
  /-- Header of the best chain at a height; `notSupported` by default. -/
  getBlockHeader : Nat → Except WitnessResolverError BlockHeader := fun _ => .error .notSupported
  checkChainNet : ChainNet → Except WitnessResolverError Unit

/-- A resolver backed by the simulated chain of network `net`. Like rgb-ops's Esplora and
bitcoind indexers, it compares chain hashes only (`check_chain_net`), so it serves every chain
net with `net`'s genesis block: signet and custom signet share one. An Electrum indexer also
fetches a known transaction of the requested chain net, so a custom-signet server refuses
`bitcoinSignet`. Positions are Bitcoin positions whatever `net` is (`WitnessPos::bitcoin`); a
block time before Bitcoin's first block is `invalidResolverData`. -/
def Chain.resolver (c : Chain) (net : ChainNet) : Resolver where
  resolveWitness t :=
    match c.findMined? t with
    | some (tx, b) => match WitnessPos.bitcoin b.height b.timestamp with
      | some pos => .ok (.resolved tx (.mined pos))
      | none => .error .invalidResolverData
    | none => match c.findMempool? t with
      | some tx => .ok (.resolved tx .tentative)
      | none => .ok .unresolved
  getBlockHeader h := match c.header? h with
    | some hd => .ok hd
    | none => .error (.resolverIssue none "no block at height")
  checkChainNet n := if n.chainHashName == net.chainHashName then .ok () else .error .wrongChainNet

/-- Witnesses carried by a consignment resolve as tentative without asking the
indexer, so an unbroadcast transfer can be validated (`AnyResolver`). -/
def Resolver.withConsignmentTxes (r : Resolver) (txes : List Tx) : Resolver :=
  { r with resolveWitness := fun t =>
      match txes.find? (·.txid == t) with
      | some tx => .ok (.resolved tx .tentative)
      | none => r.resolveWitness t }

/-- The resolver rgb-lib validates genesis-only contracts with (`DumbResolver`): it accepts
any chain and is never asked about a witness, where rgb-lib's answer is `unreachable!()`. The
model answers that question with a resolver issue. -/
def Resolver.dumb : Resolver where
  resolveWitness t := .error (.resolverIssue (some t) "DumbResolver resolves no witness")
  checkChainNet _ := .ok ()

end Rgb
