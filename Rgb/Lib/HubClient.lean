import Rgb.Lib.Wallet

/-!
# A multisig wallet's hub client

How a multisig wallet calls its hub (`MultisigHubClient`) and what the hub changes in the
operations every wallet shares (`MultisigWallet`'s `WalletCore`, `WalletOffline` and
`WalletOnline` methods): its colored and `get_address` addresses come from the hub, its syncs
reveal the indices the hub handed out, the decisions on its transfers are registered there, it
exchanges no consignment out of band, it leaves the data it received on the proxies and it
refuses received mints. A singlesig wallet answers each hook as rgb-lib's defaults do.
-/

namespace Rgb.Lib

open Multisig

/-- The error of a call no hub answers (reqwest's text, `req_err`). -/
def hubUnreachable (url route : String) : Error :=
  .multisigHubService s!"error sending request for url ({url}/{route})"

/-- The world with the hub at `url` replaced, or added. -/
def World.withHub (w : World) (url : String) (h : Hub) : World :=
  if w.hubs.any (·.1 == url) then
    { w with hubs := w.hubs.map fun (u, x) => if u == url then (u, h) else (u, x) }
  else { w with hubs := w.hubs ++ [(url, h)] }

/-- A call of `route` to the hub at `url` as `u`, its errors mapped as rgb-lib maps them
(`map_hub_error`). -/
def hubAt {α : Type} (url route : String) (u : HubUser)
    (f : Hub → HubUser → Except HubError (α × Hub)) : Net α := do
  let world ← get
  let some h := world.hubs.lookup url | throw (hubUnreachable url route)
  if h.unanswered.contains route then throw (hubUnreachable url route)
  match f h u with
  | .ok (a, h') => set (world.withHub url h'); return a
  | .error e => throw e.toError

namespace Wallet

/-- A call to the wallet's hub; without a hub session rgb-lib panics (`hub_client`). -/
def hubCall {α : Type} (w : Wallet) (route : String)
    (f : Hub → HubUser → Except HubError (α × Hub)) : Net α := do
  let some s := w.hub | throw (.internal "missing hub client")
  hubAt s.url route s.user f

/-- A read of the wallet's hub. -/
def hubRead {α : Type} (w : Wallet) (route : String) (f : Hub → HubUser → Except HubError α) :
    Net α :=
  w.hubCall route fun h u => (f h u).map (·, h)

/-- `is_cosigner`: the role the hub gave at `go_online`. -/
def isCosigner (w : Wallet) : Bool := w.hub.any (·.role == .cosigner)

/-- `supports_out_of_band_exchange`: a multisig wallet does not. -/
def supportsOutOfBand (w : Wallet) : Bool := !w.isMultisig

/-- `releases_received_transfer_data`: a multisig wallet leaves the data it received on the
proxies, for the other cosigners. -/
def releasesReceivedData (w : Wallet) : Bool := !w.isMultisig

/-- `get_hub_fail_status`: whether the hub registered a failure of batch `bi`. -/
def hubFailStatus (w : Wallet) (bi : Nat) : Net Bool := do
  if !w.isMultisig then return false
  let s ← w.hubRead "transferstatus" fun h u => h.getTransferStatus u bi
  return s.any (!·.accepted)

/-- `set_hub_accept_status` before batch `bi` is accepted or broadcast: a cosigner registers its
acceptance (`some true`) or learns a failure came first (`some false`); a watch-only wallet takes
the registered decision, `none` without one. A singlesig wallet accepts. -/
def hubAcceptStatus (w : Wallet) (bi : Nat) : Net (Option Bool) := do
  if !w.isMultisig then return some true
  if w.isCosigner then
    let now ← Net.now
    let accept := w.hubCall "transferstatus" fun h u => h.setTransferStatus u bi true now
    match ← Net.attempt accept with
    | .ok _ => return some true
    | .error .multisigTransferStatusMismatch => return some false
    | .error e => throw e
  let s ← w.hubRead "transferstatus" fun h u => h.getTransferStatus u bi
  return s.map (·.accepted)

/-- `set_hub_fail_status`, the first step of failing batch `bi`: a cosigner registers the failure,
refused when an acceptance came first. -/
def setHubFailStatus (w : Wallet) (bi : Nat) : Net Unit := do
  if w.isMultisig && w.isCosigner then
    let now ← Net.now
    discard <| w.hubCall "transferstatus" fun h u => h.setTransferStatus u bi false now

/-- The scripts revealed once `get_new_addresses` reveals from the local derivation index
(`unwrap_or(0)`) to `first + count`: indices up to `first + count - 1` when none was revealed,
up to `first + count` otherwise. -/
def hubRevealNext (next first count : Nat) : Nat :=
  if next == 0 then first + count else max next (first + count + 1)

/-- Keychain `kc` with `next` scripts revealed. -/
def setRevealed (w : Wallet) (kc : KeychainKind) (next : Nat) : Wallet :=
  match kc with
  | .external => { w with coloredNext := next }
  | .internal => { w with vanillaNext := next }

/-- A multisig wallet's `get_new_addresses(kc, 1)`: the hub hands out the keychain's next index
(`bump_address_indices`), the scripts are revealed (`hubRevealNext`) and the one at that index is
the address. -/
def hubNewAddress (w : Wallet) (kc : KeychainKind) : Net (Script × Wallet) := do
  let first ← w.hubCall "bumpaddressindices" fun h u => h.bumpAddressIndices u 1 (kc == .internal)
  return (w.spk kc first, w.setRevealed kc (hubRevealNext (w.revealed kc) first 1))

/-- `get_output_address(External)`: a multisig wallet's comes from the hub. -/
def coloredOutputAddressN (w : Wallet) : Net (Script × Wallet) :=
  if w.isMultisig then w.hubNewAddress .external else pure w.coloredOutputAddress

/-- `get_new_address`: a multisig wallet's comes from the hub. -/
def newColoredAddressN (w : Wallet) : Net (Script × Wallet) :=
  if w.isMultisig then w.hubNewAddress .external else pure w.newColoredAddress

/-- The hub part of a multisig wallet's `sync_wallet`: each keychain revealed up to the index the
hub handed out last (`get_current_address_indices`). -/
def revealHubIndices (w : Wallet) (world : World) : Result Wallet := do
  if !w.isMultisig then return w
  let (int, ext) ← ((w.hubRead "getcurrentaddressindices" fun h u =>
    h.currentAddressIndices u).exec world).1
  let up (next : Nat) : Option Nat → Nat
    | some i => max next (i + 1)
    | none => next
  return { w with vanillaNext := up w.vanillaNext int, coloredNext := up w.coloredNext ext }

end Wallet

end Rgb.Lib
