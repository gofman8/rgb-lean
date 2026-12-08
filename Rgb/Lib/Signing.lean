import Rgb.Lib.Wallet

/-!
# Signing PSBTs

`sign_psbt` and `finalize_psbt` as BDK runs them for a wallet's descriptors. A begin's PSBT
carries each input's UTXOs and the keys of its script with their origins, and the keys of each
output's script the wallet indexes; signing writes them again (`update_psbt_with_descriptor`).
The wallet's signers (none for a watch-only wallet) sign the inputs naming a key of theirs,
colored keychain first, once the key they derive there is the one named: the key-path or ECDSA
signature and one per leaf of a script path, each over the input's BIP 341 or BIP 143 message
under its sighash type. The finalizer gives each input it can satisfy its final witness and, once
every input is final, clears the outputs' key origins.
-/

namespace Rgb.Lib

/-- BDK `TapLeavesOptions`: the script-path leaves a signer signs (`All`, `Include`, `Exclude`,
`None`). -/
inductive TapLeavesOptions where
  | all
  | including (leaves : List Digest)
  | excluding (leaves : List Digest)
  | none
  deriving DecidableEq, Repr, Inhabited

/-- Whether a signer signs in the leaf of hash `l`. -/
def TapLeavesOptions.signs : TapLeavesOptions → Digest → Bool
  | .all, _ => true
  | .including ls, l => ls.contains l
  | .excluding ls, l => !ls.contains l
  | .none, _ => false

/-- BDK `SignOptions`, as far as a wallet's descriptors read them. -/
structure SignOptions where
  trustWitnessUtxo : Bool := false
  allowAllSighashes : Bool := false
  tryFinalize : Bool := true
  tapLeavesOptions : TapLeavesOptions := .all
  signWithTapInternalKey : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- `extract_tx` as rgb-lib reports it; where rust-bitcoin panics, the panic's message. -/
def extractSigned (p : Psbt) : Result Tx :=
  p.extractTx.mapError fun
    | .utxoOutOfBounds => .internal ExtractTxError.utxoOutOfBounds.message
    | e => .internal s!"Error from bdk extracting TX: {e.message}"

/-- BDK's `SignerError::InvalidKey` text. -/
def invalidKeyText : String :=
  "The private key in use has the right fingerprint but derives differently than expected"

/-- `check_psbt_parsable`: a PSBT whose RGB data are stripped must parse back
(`Psbt::deserialize`), which fails when its global map passes `MAX_VEC_SIZE` bytes. -/
def checkPsbtParsable (p : Psbt) (unmodifiable : Bool) : Result Unit :=
  if p.globalMapLen unmodifiable > maxVecSize then
    .error (.internal "PSBT can't be parsed back: bitcoin consensus encoding error")
  else .ok ()

/-- `push_rgb_transition` as rgb-lib reports a transition too big to serialize. -/
def pushedTransitionsFit (bundles : List (ContractId × List Transition)) : Result Unit :=
  bundles.forM fun (_, ts) => ts.forM fun t =>
    (RgbPsbt.serializeTransition t.id t).mapError fun e => .internal s!"RGB PSBT error: {e.message}"

namespace Wallet

/-- The name a keychain's scripts are derived under (`Wallet.script`). -/
def keychainName (w : Wallet) : KeychainKind → String
  | .external => "colored"
  | .internal => vanillaKeychainName w.keys.vanillaKeychain

/-- The origin of the key at index `i` of keychain `kc`. -/
def keyOrigin (w : Wallet) (kc : KeychainKind) (i : Nat) : KeyOrigin :=
  ⟨w.fingerprint, w.keys.witnessVersion.purpose, w.keychainName kc, i⟩

/-- The origin of cosigner `c`'s key at index `i` of keychain `kc` of a multisig descriptor: its
fingerprint, the multisig purpose and the keychain its singlesig wallet names. -/
def cosignerOrigin (c : Cosigner) (kc : KeychainKind) (i : Nat) : KeyOrigin :=
  let keychain := match kc with
    | .external => "colored"
    | .internal => vanillaKeychainName (c.vanillaKeychain.getD keychainBtc)
  ⟨c.masterFingerprint, purposeMultisig, keychain, i⟩

/-- The hash of the `multi_a` leaf of a multisig wallet's script `s` (symbolic: named by `s`). -/
def multisigLeaf (s : Script) : Digest := Digest.of Tag.tapLeaf [encode s]

/-- The key fields BDK writes for a script it indexes (`update_with_descriptor_unchecked` of the
descriptor at its index): a segwit v0 key and its origin; a taproot key as the internal key, with
its origin; a multisig script's cosigner keys, each with the script's leaf and its origin. -/
def keysOf (w : Wallet) (s : Script) : PsbtKeys :=
  match w.ownerOf s, w.keys with
  | none, _ => {}
  | some (kc, i), .multisig msk _ =>
    { tapKeyOrigins := OrdMap.ofList (msk.cosigners.map fun c =>
        let o := cosignerOrigin c kc i
        (taprootScript o.fingerprint o.keychain o.index, ([multisigLeaf s], o))) }
  | some (kc, i), .singlesig _ =>
    match w.keys.witnessVersion with
    | .taproot =>
      { tapInternalKey := some s, tapKeyOrigins := OrdMap.ofList [(s, ([], w.keyOrigin kc i))] }
    | .segwitV0 => { bip32Derivation := OrdMap.ofList [(s, w.keyOrigin kc i)] }

/-- The key of keychain `kc` at origin `o` (`DescriptorXKey::matches`, then the derivation):
fingerprint, purpose and keychain match; the key is named by its script. -/
def originScript? (w : Wallet) (kc : KeychainKind) (o : KeyOrigin) : Option Script :=
  if o.fingerprint == w.fingerprint && o.purpose == w.keys.witnessVersion.purpose &&
    o.keychain == w.keychainName kc then some (w.script o.keychain o.index) else none

/-- The PSBT of a begin: BDK gives each input the output it spends and the keys of its script
(`get_psbt_input`), rgb-lib the transaction it spends (`add_non_witness_utxos`), both from the
transactions BDK holds; each output gets the keys of its script (`update_psbt_with_descriptor`). -/
def psbtOf (w : Wallet) (tx : Tx) : Psbt :=
  { tx, inputs := tx.inputs.map fun i =>
      let prev := (w.bdk.tx? i.prevout.txid).map (·.tx)
      let out := prev.bind (·.outputAt? i.prevout.vout)
      { toPsbtKeys := (out.map (w.keysOf ·.script)).getD {}, witnessUtxo := out
        nonWitnessUtxo := prev }
    outputs := PsbtKeys.trim (tx.outputs.map (w.keysOf ·.script)) }

/-- `update_psbt_with_descriptor`: the keys of the script of each input's UTXO (`get_utxo_for`)
and of each output BDK indexes, written over the PSBT's. -/
def updateKeys (w : Wallet) (p : Psbt) : Psbt :=
  { p with
    inputs := p.inputs.zipIdx.map fun (i, k) => match p.utxoFor? k with
      | some u => { i with toPsbtKeys := i.toPsbtKeys.update (w.keysOf u.script) }
      | none => i
    outputs := PsbtKeys.trim (p.tx.outputs.zipIdx.map fun (o, j) =>
      (p.outputs.getD j {}).update (w.keysOf o.script)) }

/-- The cosigners of a multisig wallet's keychain `kc` in its descriptor's `multi_a` order:
sorted by their keys' text (`build_descriptors`). -/
def multisigOrder (w : Wallet) (mk : MultisigKeys) (kc : KeychainKind) : List Cosigner :=
  let net := w.data.bitcoinNetwork
  let colored := kc == .external
  let text (c : Cosigner) : String := ((c.key net colored).toOption).getD
    (multisigKey c.masterFingerprint (coinType net colored)
      (if colored then c.accountXpubColored else c.accountXpubVanilla)
      (if colored then keychainRgb else c.vanillaKeychain.getD keychainBtc))
  mk.cosigners.mergeSort fun a b => decide (text a ≤ text b)

/-- The keychain and index of a multisig descriptor the input's keys name
(`derive_from_psbt_input`, colored descriptor first): of the ECDSA keys, else of the taproot ones,
the last per fingerprint; the first cosigner key in `multi_a` order whose origin is named there
with the key derived at it. -/
def multisigIndex? (w : Wallet) (mk : MultisigKeys) (i : PsbtInput) :
    Option (KeychainKind × Nat) :=
  let pick (kc : KeychainKind) (l : List (Script × KeyOrigin)) : Option (KeychainKind × Nat) :=
    (w.multisigOrder mk kc).findSome? fun c => do
      let (key, o) ← (l.filter (·.2.fingerprint == c.masterFingerprint)).getLast?
      if o == cosignerOrigin c kc o.index && key == taprootScript o.fingerprint o.keychain o.index
      then some (kc, o.index) else none
  [KeychainKind.external, .internal].findSome? fun kc =>
    pick kc i.bip32Derivation.toList <|>
      pick kc (i.tapKeyOrigins.toList.map fun (key, _, o) => (key, o))

/-- A multisig wallet's `tr(K,multi_a(t,...))` satisfied on input `k` (miniscript's satisfier)
once its descriptor is found, by the spent script, else by the input's keys: the key-path
signature whoever made it; else the leaf, with the signatures of the cosigner keys in it, taken
in reverse `multi_a` order up to the keychain's threshold, which they must reach. -/
def multisigWitness (w : Wallet) (mk : MultisigKeys) (p : Psbt) (k : Nat) : Option TxSig := do
  let i ← p.inputs[k]?
  let (kc, j) ← ((p.utxoFor? k).bind fun u => w.ownerOf u.script) <|> w.multisigIndex? mk i
  if let some s := i.tapKeySig then return s
  let leaf := multisigLeaf (w.spk kc j)
  let threshold := if kc == .external then mk.thresholdColored else mk.thresholdVanilla
  let sigs := (w.multisigOrder mk kc).reverse.filterMap fun c =>
    let o := cosignerOrigin c kc j
    i.tapScriptSigs.find? fun s =>
      s.script == taprootScript o.fingerprint o.keychain o.index && s.leaf == some leaf
  let first :: rest := sigs.take threshold | none
  if sigs.length < threshold then none
  return { script := w.spk kc j, msg := first.msg, ty := first.ty, leaf := some leaf
           cosigs := rest.map fun s => ⟨s.msg, s.ty⟩ }

/-- The script of keychain `kc` at the index the input's keys name (`derive_from_psbt_input`): of
its ECDSA keys, else of its taproot ones, the last with the wallet's fingerprint, whose purpose
and keychain are `kc`'s and whose key is the one derived there. -/
def keysScript? (w : Wallet) (kc : KeychainKind) (i : PsbtInput) : Option Script :=
  let pick (l : List (Script × KeyOrigin)) : Option Script := do
    let (key, o) ← (l.filter (·.2.fingerprint == w.fingerprint)).getLast?
    let s ← w.originScript? kc o
    if s == key then some s else none
  pick i.bip32Derivation.toList <|> pick (i.tapKeyOrigins.toList.map fun (key, _, o) => (key, o))

/-- `finalize_psbt` on every input: a final one stays; another is satisfied by the descriptor
of its UTXO's script BDK indexes, else of the keys it names on a keychain of the wallet: `tr(K)`
by the key-path signature whoever made it, `wpkh(K)` by the signature of `K`, a multisig wallet's
descriptor by the key-path signature or its leaf's cosigner signatures (`multisigWitness`). A
satisfied input keeps its UTXOs and gets its final witness. Once every input is final, the
outputs lose their key origins (`bip32_derivation`, `tap_key_origins`). Gives whether every input
is final. -/
def finalizeInputs (w : Wallet) (p : Psbt) : Psbt × Bool := Id.run do
  let mut inputs : List PsbtInput := []
  let mut all := true
  for (i, k) in p.inputs.zipIdx do
    if i.finalWitness.isSome then
      inputs := inputs ++ [i]
      continue
    let desc := ((p.utxoFor? k).bind fun u => (w.ownerOf u.script).map fun (kc, j) => w.spk kc j)
      <|> [KeychainKind.external, .internal].findSome? (w.keysScript? · i)
    let sig := match w.keys with
      | .multisig msk _ => w.multisigWitness msk p k
      | .singlesig _ => desc.bind fun s => match w.keys.witnessVersion with
        | .taproot => i.tapKeySig
        | .segwitV0 => i.partialSigs.find? (·.script == s)
    match sig with
    | some x =>
      inputs := inputs ++
        [{ witnessUtxo := i.witnessUtxo, nonWitnessUtxo := i.nonWitnessUtxo, finalWitness := x }]
    | none =>
      inputs := inputs ++ [i]
      all := false
  let outputs := if !all then p.outputs else
    PsbtKeys.trim (p.outputs.map ({ · with bip32Derivation := {}, tapKeyOrigins := {} }))
  return ({ p with inputs, outputs }, all)

/-- The signer of keychain `kc` on input `k` (`sign_input`), BDK's checks in order: an input
final already is skipped; the first key, ECDSA ones then taproot ones, whose origin is the
signer's is the one it signs with (none: skipped), and the key it derives there must be that key;
a non-witness UTXO must validate and agree with the witness UTXO; without one, every input must
spend a taproot output unless the witness UTXO is trusted; the sighash type; then (taproot) the
key-path signature when the key is the internal one, and a signature per leaf of the key the
options let it sign and it has not signed, each over BIP 341's message under the input's sighash
type (DEFAULT when none), or (segwit v0) the ECDSA signature over BIP 143's (ALL when none).
The error is BDK's `SignerError` text. -/
def signInput (w : Wallet) (kc : KeychainKind) (opts : SignOptions) (p : Psbt) (k : Nat) :
    Except String Psbt := do
  let some i := p.inputs[k]? | return p
  let some txin := p.tx.inputs[k]? | return p
  if i.finalWitness.isSome then return p
  let named := i.bip32Derivation.toList ++ i.tapKeyOrigins.toList.map fun (key, _, o) => (key, o)
  let some (key, derived) := named.findSome? fun (key, o) => (w.originScript? kc o).map (key, ·)
    | return p
  if key != derived then throw invalidKeyText
  if i.nonWitnessUtxo.isSome then
    let some prev := i.validatedPrevout? txin.prevout | throw "Invalid non-witness UTXO"
    if i.witnessUtxo.any (· != prev) then throw "Invalid non-witness UTXO"
  else if !opts.trustWitnessUtxo && i.witnessUtxo.isSome then
    if !((p.inputs.zip p.tx.inputs).all fun (j, t) =>
        ((j.validatedPrevout? t.prevout) <|> j.witnessUtxo).any (·.script.isTaproot)) then
      throw "Missing non-witness UTXO"
  let nonStandard := "The psbt contains a non standard sighash"
  match w.keys.witnessVersion with
  | .taproot =>
    if !opts.allowAllSighashes && !(i.sighashType.all ([0, 1].contains ·)) then throw nonStandard
    let signKey := i.tapInternalKey == some key && i.tapKeySig.isNone && opts.signWithTapInternalKey
    let leaves := (((i.tapKeyOrigins.find? key).map (·.1)).getD []).filter fun l =>
      opts.tapLeavesOptions.signs l && !(i.tapScriptSigs.any fun s =>
        s.script == key && s.leaf == some l)
    if !signKey && leaves.isEmpty then return p
    -- `compute_tap_sighash`: every input's UTXO, this one's only under ANYONECANPAY
    let ty := i.sighashType.getD 0
    if !tapSighashType ty then throw "Invalid SIGHASH for the signing context in use"
    let utxos := (List.range p.inputs.length).map p.utxoFor?
    let missing := if ty &&& 0x80 != 0 then (utxos[k]?).join.isNone else utxos.any (·.isNone)
    if missing then throw "Missing witness UTXO"
    let sig (leaf : Option Digest) : Except String TxSig :=
      match p.tx.sighashTaproot k utxos ty leaf with
      | some msg => pure { script := key, msg, ty, leaf }
      | none => throw "Error while computing the hash to sign a Taproot input: sighash single"
    let mut i := i
    if signKey then i := { i with tapKeySig := some (← sig none) }
    for l in leaves do
      i := { i with tapScriptSigs := (← sig (some l)).insertInto i.tapScriptSigs }
    return { p with inputs := p.inputs.set k i }
  | .segwitV0 =>
    if !opts.allowAllSighashes && i.sighashType.any (· != 1) then throw nonStandard
    if i.partialSigs.any (·.script == key) then return p
    -- `sighash_ecdsa`
    let pre := "Error computing the sighash: "
    let some spent := i.witnessUtxo <|> i.validatedPrevout? txin.prevout
      | throw (pre ++ "missing spend utxo in PSBT")
    if spent.script.isTaproot then
      throw (pre ++ "attempt to sign an input with the wrong signing algorithm")
    let ty := i.sighashType.getD 1
    if !ecdsaSighashType ty then throw (pre ++ "invalid sighash type")
    let i := { i with partialSigs := ({ script := key, msg := p.tx.sighashV0 k spent ty, ty }
      : TxSig).insertInto i.partialSigs }
    return { p with inputs := p.inputs.set k i }

/-- `sign_with_signers`: the keys BDK writes (`updateKeys`); unless the witness UTXOs are
trusted and unless every input is verified taproot (its transaction held by BDK, else its
validated non-witness UTXO, spends a taproot output), every input needs a valid non-witness
UTXO; every sighash type must be the default or ALL unless all are allowed; the colored then the
vanilla signer on each input; then, with `tryFinalize`, the inputs it can finalize are final.
The error is BDK's text. -/
def signPsbtImpl (w : Wallet) (p : Psbt) (opts : SignOptions) : Except String Psbt := do
  let p := w.updateKeys p
  if !opts.trustWitnessUtxo then
    let pairs := p.inputs.zip p.tx.inputs
    let verified (i : PsbtInput) (o : Outpoint) : Bool := match w.bdk.tx? o.txid with
      | some b => (b.tx.outputAt? o.vout).any (·.script.isTaproot)
      | none => (i.validatedPrevout? o).any (·.script.isTaproot)
    if !(pairs.all fun (i, t) => verified i t.prevout) then
      for (i, t) in pairs do
        if i.nonWitnessUtxo.isNone then throw "Missing non-witness UTXO"
        if (i.validatedPrevout? t.prevout).isNone then throw "Invalid non-witness UTXO"
  if !opts.allowAllSighashes && !(p.inputs.all (·.sighashType.all ([0, 1].contains ·))) then
    throw "The psbt contains a non standard sighash"
  let mut p := p
  if !w.keys.watchOnly then
    for kc in [KeychainKind.external, .internal] do
      for k in List.range p.inputs.length do
        p ← w.signInput kc opts p k
  return if opts.tryFinalize then (w.finalizeInputs p).1 else p

/-- `sign_psbt`: the PSBT read, then `signPsbtImpl`, whose error rgb-lib reports as internal. -/
def signPsbt (w : Wallet) (psbt : Except String Psbt) (opts : SignOptions := {}) :
    Result Psbt := do
  (w.signPsbtImpl (← readPsbt psbt) opts).mapError (.internal s!"Error from bdk signing: {·}")

/-- `finalize_psbt`: the PSBT read and finalized, refused unless every input is final. -/
def finalizePsbt (w : Wallet) (psbt : Except String Psbt) : Result Psbt := do
  let (p, ok) := w.finalizeInputs (← readPsbt psbt)
  if !ok then throw .cannotFinalizePsbt
  return p

end Wallet

end Rgb.Lib
