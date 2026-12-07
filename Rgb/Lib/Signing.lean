import Rgb.Lib.Wallet

/-!
# Signing PSBTs

`sign_psbt` and `finalize_psbt` as BDK runs them for a wallet's descriptors. A begin's PSBT
carries each input's UTXOs and key origin; the wallet's signers (none for a watch-only wallet)
sign the inputs whose origin is theirs, colored keychain first; the finalizer gives each input it
can satisfy its final witness. A signature is symbolic: the script of the signing key and the
txid.
-/

namespace Rgb.Lib

/-- BDK `SignOptions`, as far as a wallet's descriptors read them. -/
structure SignOptions where
  trustWitnessUtxo : Bool := false
  allowAllSighashes : Bool := false
  tryFinalize : Bool := true
  signWithTapInternalKey : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- `extract_tx` as rgb-lib reports it; where rust-bitcoin panics, the panic's message. -/
def extractSigned (p : Psbt) : Result Tx :=
  p.extractTx.mapError fun
    | .utxoOutOfBounds => .internal ExtractTxError.utxoOutOfBounds.message
    | e => .internal s!"Error from bdk extracting TX: {e.message}"

/-- A taproot sighash type (`taproot_hash_ty`). -/
def tapSighashType (n : Nat) : Bool := [0, 1, 2, 3, 0x81, 0x82, 0x83].contains n

/-- A standard ECDSA sighash type (`ecdsa_hash_ty`). -/
def ecdsaSighashType (n : Nat) : Bool := [1, 2, 3, 0x81, 0x82, 0x83].contains n

namespace Wallet

/-- The name a keychain's scripts are derived under (`Wallet.script`). -/
def keychainName (w : Wallet) : KeychainKind → String
  | .external => "colored"
  | .internal => vanillaKeychainName w.keys.vanillaKeychain

/-- The origin of the key at index `i` of keychain `kc`. -/
def keyOrigin (w : Wallet) (kc : KeychainKind) (i : Nat) : KeyOrigin :=
  ⟨w.fingerprint, w.keys.witnessVersion.purpose, w.keychainName kc, i⟩

/-- The origin of a script BDK indexes (`index_of_spk`); a multisig script has none, its keys
are the cosigners'. -/
def originOf? (w : Wallet) (s : Script) : Option KeyOrigin :=
  if w.isMultisig then none else (w.ownerOf s).map fun (kc, i) => w.keyOrigin kc i

/-- The origin of cosigner `c`'s key at index `i` of keychain `kc` of a multisig descriptor: its
fingerprint, the multisig purpose and the keychain its singlesig wallet names. -/
def cosignerOrigin (c : Cosigner) (kc : KeychainKind) (i : Nat) : KeyOrigin :=
  let keychain := match kc with
    | .external => "colored"
    | .internal => vanillaKeychainName (c.vanillaKeychain.getD keychainBtc)
  ⟨c.masterFingerprint, purposeMultisig, keychain, i⟩

/-- The origins of the leaf keys of a multisig script BDK indexes: every cosigner's. -/
def leafOriginsOf (w : Wallet) (s : Script) : List KeyOrigin :=
  match w.keys.multisig?, w.ownerOf s with
  | some k, some (kc, i) => k.cosigners.map (cosignerOrigin · kc i)
  | _, _ => []

/-- The script of the key of keychain `kc` at origin `o`: fingerprint, purpose and keychain
match. -/
def originScript? (w : Wallet) (kc : KeychainKind) (o : KeyOrigin) : Option Script :=
  if o.fingerprint == w.fingerprint && o.purpose == w.keys.witnessVersion.purpose &&
    o.keychain == w.keychainName kc then some (w.script o.keychain o.index) else none

/-- The PSBT of a begin: BDK gives each input the output it spends and its key origin
(`get_psbt_input`), rgb-lib the transaction it spends (`add_non_witness_utxos`), both from the
transactions BDK holds. -/
def psbtOf (w : Wallet) (tx : Tx) : Psbt :=
  { tx, inputs := tx.inputs.map fun i =>
      let prev := (w.bdk.tx? i.prevout.txid).map (·.tx)
      let out := prev.bind (·.outputAt? i.prevout.vout)
      { witnessUtxo := out, nonWitnessUtxo := prev, origin := out.bind (w.originOf? ·.script)
        leafOrigins := (out.map (w.leafOriginsOf ·.script)).getD [] } }

/-- A multisig wallet's `multi_a` satisfied on input `k`: the input spends a script of the wallet
(or its leaf origins name a cosigner key of it), signed by as many distinct cosigner keys of that
index as the keychain's threshold; the witness then names the spent script. -/
def multisigWitness (w : Wallet) (mk : MultisigKeys) (p : Psbt) (k : Nat) : Option TxSig := do
  let i ← p.inputs[k]?
  let byOrigin := i.leafOrigins.findSome? fun o =>
    [KeychainKind.external, .internal].find? (fun kc => mk.cosigners.any fun c =>
      cosignerOrigin c kc o.index == o) |>.map (·, o.index)
  let (kc, j) ← ((p.utxoFor? k).bind fun u => w.ownerOf u.script) <|> byOrigin
  let keys := mk.cosigners.map fun c =>
    let o := cosignerOrigin c kc j
    taprootScript o.fingerprint o.keychain o.index
  let signers := ((i.tapScriptSigs.filter fun x => keys.contains x.script).map (·.script)).eraseDups
  let threshold := if kc == .external then mk.thresholdColored else mk.thresholdVanilla
  if signers.length < threshold then none
  return ⟨w.spk kc j, p.tx.txid⟩

/-- `finalize_psbt` on every input: a final one stays; another is satisfied by the descriptor
of its UTXO's script BDK indexes, else of its key origin on a keychain of the wallet: `tr(K)` by
the key-path signature whoever made it, `wpkh(K)` by the signature of `K`, a multisig wallet's
`multi_a` by its threshold of cosigner signatures (`multisigWitness`). A satisfied input
keeps its UTXOs and gets its final witness. Gives whether every input is final. -/
def finalizeInputs (w : Wallet) (p : Psbt) : Psbt × Bool := Id.run do
  let mut inputs : List PsbtInput := []
  let mut all := true
  for (i, k) in p.inputs.zipIdx do
    if i.finalWitness.isSome then
      inputs := inputs ++ [i]
      continue
    let desc := ((p.utxoFor? k).bind fun u => (w.ownerOf u.script).map fun (kc, j) => w.spk kc j)
      <|> i.origin.bind fun o => [KeychainKind.external, .internal].findSome? (w.originScript? · o)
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
  return ({ p with inputs }, all)

/-- The signer of keychain `kc` on input `k` (`sign_input`), BDK's checks in order: an input
final already or of another key is skipped; a non-witness UTXO must validate and agree with the
witness UTXO; without one, every input must spend a taproot output unless the witness UTXO is
trusted; the sighash type; then the key-path signature and the script-path signatures of its
leaf keys (taproot) or the ECDSA one (segwit v0).
The error is BDK's `SignerError` text. -/
def signInput (w : Wallet) (kc : KeychainKind) (opts : SignOptions) (p : Psbt) (k : Nat) :
    Except String Psbt := do
  let some i := p.inputs[k]? | return p
  let some txin := p.tx.inputs[k]? | return p
  if i.finalWitness.isSome then return p
  let keyPath := i.origin.bind (w.originScript? kc)
  -- the leaf keys of a script path that are this signer's (a cosigner's key of a multisig input)
  let leaves := i.leafOrigins.filterMap (w.originScript? kc)
  if keyPath.isNone && leaves.isEmpty then return p
  let s := keyPath.getD (leaves.headD default)
  if i.nonWitnessUtxo.isSome then
    let some prev := i.validatedPrevout? txin.prevout | throw "Invalid non-witness UTXO"
    if i.witnessUtxo.any (· != prev) then throw "Invalid non-witness UTXO"
  else if !opts.trustWitnessUtxo && i.witnessUtxo.isSome then
    if !((p.inputs.zip p.tx.inputs).all fun (j, t) =>
        ((j.validatedPrevout? t.prevout) <|> j.witnessUtxo).any (·.script.isTaproot)) then
      throw "Missing non-witness UTXO"
  let sig : TxSig := ⟨s, p.tx.txid⟩
  let nonStandard := "The psbt contains a non standard sighash"
  match w.keys.witnessVersion with
  | .taproot =>
    if !opts.allowAllSighashes && !(i.sighashType.all ([0, 1].contains ·)) then throw nonStandard
    let signKey := keyPath.isSome && i.tapKeySig.isNone && opts.signWithTapInternalKey
    let newLeaves := leaves.filter fun l => !(i.tapScriptSigs.any (·.script == l))
    if !signKey && newLeaves.isEmpty then return p
    -- `compute_tap_sighash`: every input's UTXO, this one's only for ANYONECANPAY
    let ty := i.sighashType.getD 0
    if !tapSighashType ty then throw "Invalid SIGHASH for the signing context in use"
    let missing := if ty &&& 0x80 != 0 then (p.utxoFor? k).isNone
      else (List.range p.inputs.length).any fun j => (p.utxoFor? j).isNone
    if missing then throw "Missing witness UTXO"
    let i := if signKey then { i with tapKeySig := some sig } else i
    let i := { i with tapScriptSigs := i.tapScriptSigs ++ newLeaves.map (⟨·, p.tx.txid⟩) }
    return { p with inputs := p.inputs.set k i }
  | .segwitV0 =>
    if !opts.allowAllSighashes && i.sighashType.any (· != 1) then throw nonStandard
    if i.partialSigs.any (·.script == s) then return p
    -- `sighash_ecdsa`
    let pre := "Error computing the sighash: "
    let some spent := i.witnessUtxo <|> i.validatedPrevout? txin.prevout
      | throw (pre ++ "missing spend utxo in PSBT")
    if spent.script.isTaproot then
      throw (pre ++ "attempt to sign an input with the wrong signing algorithm")
    if !(i.sighashType.all ecdsaSighashType) then throw (pre ++ "invalid sighash type")
    return { p with inputs := p.inputs.set k { i with partialSigs := i.partialSigs ++ [sig] } }

/-- `sign_with_signers`: the wallet's key origin on each input whose UTXO it indexes
(`update_psbt_with_descriptor`); unless the witness UTXOs are trusted and unless every input is
verified taproot (its transaction held by BDK, else its validated non-witness UTXO, spends a
taproot output), every input needs a valid non-witness UTXO; every sighash type must be the
default or ALL unless all are allowed; the colored then the vanilla signer on each input; then,
with `tryFinalize`, the inputs it can finalize are final. The error is BDK's text. -/
def signPsbtImpl (w : Wallet) (p : Psbt) (opts : SignOptions) : Except String Psbt := do
  let p := { p with inputs := p.inputs.zipIdx.map fun (i, k) =>
    match (p.utxoFor? k).bind (w.originOf? ·.script) with
    | some o => { i with origin := some o }
    | none => i }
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
