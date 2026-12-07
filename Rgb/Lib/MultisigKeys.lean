import Rgb.Lib.Keys

/-!
# Multisig keys

The keys of a multisig wallet (`MultisigKeys`, `wallet/multisig.rs`): its cosigners, the
thresholds of its colored and vanilla sides, the `tr(NUMS, multi_a(...))` descriptors every
cosigner builds alike and the name of the wallet directory they give.
-/

namespace Rgb.Lib

open Bip32

/-! ## Cosigners and keys -/

/-- Most cosigners of a group: counts and thresholds are `u8`. -/
def maxCosigners : Nat := 255

/-- Internal key of the multisig descriptors on mainnet: the BIP-341 H point with a
zero chain code (`NUMS_XPUB_MAINNET`). -/
def numsXpubMainnet : String :=
  "xpub661MyMwAqRbcEYS8w7XLSVeEsBXy79zSzH1J8vCdxAZningWLdN3zgtU6QgnecKFpJFPpdzxKrwo" ++
  "aZoV44qAJewsc4kX9vGaCaBExuvJH57"

/-- The same key on the other networks (`NUMS_TPUB_TESTNET`). -/
def numsTpubTestnet : String :=
  "tpubD6NzVbkrYhZ4WLczPJWReQycCJdd6YVWXubbVUFnJ5KgU5MDQrD998ZJLSmaB7GVcCnJSDWprxmr" ++
  "GkJ6SvgQC6QAffVpqSvonXmeizXcrkN"

/-- A member of a multisig group (`Cosigner`). -/
structure Cosigner where
  accountXpubVanilla : String
  accountXpubColored : String
  /-- Vanilla keychain index; `none` counts as 0. -/
  vanillaKeychain : Option Nat := none
  masterFingerprint : String
  deriving DecidableEq, Repr, Inhabited

namespace Cosigner

/-- The cosigner of a set of keys. -/
def ofKeys (k : Keys) (vanillaKeychain : Option Nat := none) : Cosigner :=
  { accountXpubVanilla := k.accountXpubVanilla, accountXpubColored := k.accountXpubColored
    vanillaKeychain, masterFingerprint := k.masterFingerprint }

/-- `fingerprint:vanilla xpub:colored xpub:keychain` (`Display`). -/
def render (c : Cosigner) : String :=
  ":".intercalate [c.masterFingerprint, c.accountXpubVanilla, c.accountXpubColored,
    s!"{c.vanillaKeychain.getD keychainBtc}"]

/-- A `u8` in decimal, with an optional leading `+` (`u8::from_str`). -/
def parseU8? (s : String) : Option Nat :=
  let ds := match s.toList with
    | '+' :: rest => rest
    | cs => cs
  if !ds.isEmpty && ds.all Char.isDigit then
    let v := ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
    if v ≤ 255 then some v else none
  else none

/-- Parse a cosigner (`FromStr`); the keychain becomes explicit. Exactly four parts are
needed, though the error text says three or four. -/
def parse (s : String) : Result Cosigner := do
  let parts := s.splitOn ":"
  let [fp, xv, xc, kc] := parts
    | throw (.invalidCosigner s!"expected 3 or 4 colon-separated parts, got {parts.length}")
  if (parseFingerprint? fp).isNone then
    throw (.invalidCosigner s!"invalid master_fingerprint '{fp}'")
  if (Xpub.parse? xv).isNone then throw (.invalidCosigner s!"invalid vanilla xpub '{xv}'")
  if (Xpub.parse? xc).isNone then throw (.invalidCosigner s!"invalid colored xpub '{xc}'")
  let some k := parseU8? kc | throw (.invalidCosigner s!"invalid vanilla_keychain value '{kc}'")
  return { accountXpubVanilla := xv, accountXpubColored := xc, vanillaKeychain := some k
           masterFingerprint := fp }

end Cosigner

/-- Keys of a multisig wallet (`MultisigKeys`): the cosigners and the thresholds of the
colored and the vanilla side. -/
structure MultisigKeys where
  cosigners : List Cosigner
  thresholdColored : Nat
  thresholdVanilla : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A cosigner key of a multisig descriptor: `[fp/86'/coin'/0']xpub/keychain/*`. -/
def multisigKey (fp : String) (coin : Nat) (xpub : String) (keychain : Nat) : String :=
  s!"[{fp}/{purposeMultisig}'/{coin}'/{account}']{xpub}/{keychain}/*"

/-- `tr(nums/0/*,multi_a(threshold,k1,...,kn))`. -/
def trMultiA (nums : String) (threshold : Nat) (keys : List String) : String :=
  s!"tr({nums}/0/*,multi_a({threshold},{",".intercalate keys}))"

/-- A cosigner's key on the colored or the vanilla side (`build_descriptors`): its fingerprint,
then the side's xpub and its network are checked. -/
def Cosigner.key (c : Cosigner) (network : BitcoinNetwork) (colored : Bool) : Result String := do
  if (parseFingerprint? c.masterFingerprint).isNone then
    throw (.invalidCosigner s!"invalid master_fingerprint '{c.masterFingerprint}'")
  let side := if colored then "colored" else "vanilla"
  let xs := if colored then c.accountXpubColored else c.accountXpubVanilla
  let some x := Xpub.parse? xs | throw (.invalidCosigner s!"invalid {side} xpub '{xs}'")
  if x.kind != .ofNetwork network then
    throw (.invalidCosigner s!"{side} xpub '{xs}' is for the wrong network")
  let keychain := if colored then keychainRgb else c.vanillaKeychain.getD keychainBtc
  return multisigKey c.masterFingerprint (coinType network colored) x.toString keychain

/-- The keys of every cosigner, colored then vanilla. -/
def MultisigKeys.keys (k : MultisigKeys) (network : BitcoinNetwork) :
    Result (List (String × String)) :=
  k.cosigners.mapM fun c => do return (← c.key network true, ← c.key network false)

/-- Descriptors of multisig keys (`MultisigKeys::build_descriptors`). Every key path claims
purpose 86, whatever witness version made the xpubs, and repeated keys are not refused here
(`checkNewWallet` refuses them); the keys of each side are sorted, so every cosigner builds the
same descriptors. -/
def MultisigKeys.buildDescriptors (k : MultisigKeys) (network : BitcoinNetwork) :
    Result WalletDescriptors := do
  if k.cosigners.isEmpty then throw .noCosignersSupplied
  let n := k.cosigners.length
  if n > maxCosigners then throw .tooManyCosigners
  for t in [k.thresholdColored, k.thresholdVanilla] do
    if t == 0 || t > n then throw (.invalidMultisigThreshold t n)
  let keys ← k.keys network
  let sorted (l : List String) := l.mergeSort fun a b => decide (a ≤ b)
  let nums := if network == .mainnet then numsXpubMainnet else numsTpubTestnet
  return { colored := trMultiA nums k.thresholdColored (sorted (keys.map (·.1)))
           vanilla := trMultiA nums k.thresholdVanilla (sorted (keys.map (·.2))) }

/-- Directory name of a multisig wallet: the first 8 hex digits of SHA-256 of
`colored|vanilla` (a symbolic digest here). -/
def WalletDescriptors.multisigDirName (d : WalletDescriptors) : String :=
  (Digest.of "sha256" [d.colored ++ "|" ++ d.vanilla]).short

/-- `internal` text of a descriptor that repeats a key: BDK runs miniscript's sanity check
(`RepeatedPubkeys`) when it creates the wallet. -/
def repeatedKeysError : String :=
  "Error from bdk descriptor: Miniscript error: " ++
    "Miniscript contains repeated pubkeys or pubkeyhashes"

/-- The cosigner with its fingerprint in lowercase: BDK reads either case as the same bytes. -/
def Cosigner.lowerFingerprint (c : Cosigner) : Cosigner :=
  { c with masterFingerprint := c.masterFingerprint.toLower }

/-- BDK's sanity check of the descriptors (`setup_bdk`): a side whose `multi_a` repeats a key,
the same fingerprint bytes, xpub and vanilla keychain, is refused. -/
def MultisigKeys.checkRepeatedKeys (k : MultisigKeys) (network : BitcoinNetwork) : Result Unit := do
  let byValue : MultisigKeys := { k with cosigners := k.cosigners.map (·.lowerFingerprint) }
  let keys ← byValue.keys network
  let repeats (l : List String) : Bool := l.eraseDups.length != l.length
  if repeats (keys.map (·.1)) || repeats (keys.map (·.2)) then throw (.internal repeatedKeysError)

/-- Checks of `MultisigWallet::new` but the data directory's; returns the descriptors and the
wallet directory name. Addresses come from the hub, so no reuse. -/
def MultisigKeys.checkNewWallet (k : MultisigKeys) (data : WalletData) :
    Result (WalletDescriptors × String) := do
  if data.addressReuseVanilla || data.addressReuseColoredAuto then
    throw (.unsupportedAddressReuse "multisig wallets don't support it")
  let d ← k.buildDescriptors data.bitcoinNetwork
  -- `setup_new_wallet`
  if data.maxAllocationsPerUtxo == 0 then throw .noMaxAllocationsPerUtxo
  k.checkRepeatedKeys data.bitcoinNetwork
  -- `setup_rgb`
  if data.supportedSchemas.isEmpty then throw .noSupportedSchemas
  if data.bitcoinNetwork == .mainnet && !data.allowRecklessSchemas then
    if let some s := data.supportedSchemas.find? (!·.allowedOnMainnet) then
      throw (.cannotUseSchemaOnMainnet s)
  return (d, d.multisigDirName)

end Rgb.Lib
