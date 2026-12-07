import Rgb.Examples.Mint
import Rgb.Examples.Contracts

/-!
# Scenario: what the send and operation calls return

A begin gives the PSBT to sign, the batch transfer it saved (none after a dry run) and the
details: the fascia file with the entropy of its MPC commitment, the confirmations asked for, a
send's donation flag, a burn's reason as hex and a mint's operation. An end, an all-in-one call and
an out-of-band ACK completing its batch give the TXID, the batch transfer and the entropy.
-/

namespace Rgb.Examples.OperationResultsScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Examples.IfaOperations Rgb.Examples.MintScenario Rgb.Examples.ContractsScenario

/-- The operation directory of Alice's operation of `t`. -/
def aliceTx (t : Txid) : String := s!"/data/{alice5.fingerprint}/transfers/{t}"
/-- The batch transfer a wallet saved for its operation of `t`. -/
def savedIdx (w : Wallet) (t : Txid) : Option Nat := (w.db.batchByTxid? t false).map (·.idx)
/-- Alice's send to Bob of the transfer scenario, begun with `dryRun`. -/
def sendToBob (dryRun : Bool) : Result (Wallet × SendBeginResult) :=
  alice5.sendBegin world2 aliceO [(usdt, [toBob])] false 1 1 (world2.now + 3600) (dryRun := dryRun)

/-! ## Sends -/

-- the PSBT of the operation, the batch saved, the fascia in the operation's directory
#guard begun.2 ==
  { psbt := begun.1.psbtOf (opOf begun.1 begun.2.txid).tx
    batchTransferIdx := savedIdx begun.1 begun.2.txid
    details := { fasciaPath := s!"{aliceTx begun.2.txid}/fascia", minConfirmations := 1
                 entropy := (opOf begun.1 begun.2.txid).entropy, isDonation := false } } &&
  begun.2.batchTransferIdx.isSome
-- the fascia inspects with the entropy the details give, not with another one
#guard (inspectAs alice5 world2.chain begun.2.psbt.tx).isOk &&
  (alice5.inspectFascia (.ok begun.2.psbt) begun.2.details.fasciaPath
    (fasciaFile sendFascia) (some begun.2.details.entropy) 4096 4).isOk &&
  !(alice5.inspectFascia (.ok begun.2.psbt) begun.2.details.fasciaPath
    (fasciaFile sendFascia) (some (begun.2.details.entropy + 1)) 4096 4).isOk
-- a dry run reports no batch and saves none; its PSBT is the one a saved begin gives
#guard (sendToBob true).map (fun (w, r) =>
    (r.batchTransferIdx, r.psbt == begun.2.psbt, savedIdx w r.txid))
  == .ok (none, true, none)
-- a donation says so
#guard donBegun.2.details.isDonation && !begun.2.details.isDonation
-- the end reports the TXID, the batch and the entropy of the begin
#guard TransferScenario.ended.2.2 ==
  ⟨begun.2.txid, begun.2.batchTransferIdx.getD 0, begun.2.details.entropy⟩
-- the all-in-one send: a dry-run begin, then the end, with the same result
#guard (alice5.send world2 aliceO [(usdt, [toBob])] false 1 1 (world2.now + 3600)).map (·.2.2)
  == .ok TransferScenario.ended.2.2
-- it needs a wallet that can sign, then the wallet's session
#guard (({ alice5 with keys := { alice5.keys with mnemonic := none } } : Wallet).send world2
    aliceO [(usdt, [toBob])] false 1 1 (world2.now + 3600)).map (·.2.2) == .error .watchOnly
#guard (alice5.send world2 ⟨aliceO.id + 1⟩ [(usdt, [toBob])] false 1 1 (world2.now + 3600)).map
  (·.2.2) == .error .cannotChangeOnline

/-! ## Inflations, burns, links and mints -/

#guard infBegun.2 ==
  { psbt := infBegun.1.psbtOf (opOf infBegun.1 infBegun.2.txid).tx
    batchTransferIdx := some infBegunIdx
    details := { fasciaPath := s!"{aliceTx infBegun.2.txid}/fascia", minConfirmations := 1
                 entropy := (opOf infBegun.1 infBegun.2.txid).entropy } }
-- a burn without a reason, then one with a reason, given in either case and shown as lowercase hex
#guard burnBegun.2.details.burnReason == none &&
  burnBegun.2.batchTransferIdx == savedIdx burnBegun.1 burnBegun.2.txid
#guard (a2.burnBegin w1 o inf 40 (reason := some s!"AB{"".pushn '0' 61}1")).map
    (·.2.details.burnReason)
  == .ok (some s!"ab{"".pushn '0' 61}1")
-- a dry-run link reports no batch; its end reports the one it saved
#guard linkDry.2.batchTransferIdx == none &&
  (linkDryEnded.map fun (w, _, r) => some r.batchTransferIdx == savedIdx w linkDry.2.txid)
    == .ok true
-- a mint is always saved; its details name the mint operation
#guard m1.2.2 ==
  { psbt := m1.1.psbtOf mintOp.tx, batchTransferIdx := mintIdx
    details := { fasciaPath := s!"{aliceTx mintOp.txid}/fascia", minConfirmations := 1
                 entropy := mintOp.entropy, opid := mintOpid } } &&
  savedIdx aliceB1 mintOp.txid == some mintIdx

end Rgb.Examples.OperationResultsScenario
