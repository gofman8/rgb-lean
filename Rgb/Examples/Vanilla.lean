import Rgb.Examples.Operations2
import Rgb.Examples.Transfer

/-!
# Vanilla scenarios: sending bitcoin and draining

`send_btc` and `drain_to`, begun and ended: the inputs a begin reserves, dry runs, BDK's coin
selection, drains that spend reserved inputs, ends that refuse another operation's PSBT; the
wallet's transactions as `list_transactions` shows them; PSBTs as `inspect_psbt` shows them.
-/

namespace Rgb.Examples.VanillaScenario

open Rgb Rgb.Lib WalletScenario IfaOperations

/-- Alice's first vanilla address funded with 30 000 sats three times. -/
def tri : World :=
  { chain := (((({} : Chain).fund fundScript 30000 1).1.fund fundScript 30000 2).1.fund
      fundScript 30000 3).1, now := 1700000000 }
def triOn : Wallet × Online × Result Unit := alice1.goOnline tri
def t0 : Wallet := triOn.1
def tOn : Online := triOn.2.1
/-- Alice's first vanilla address funded with 5 000 and 1 120 sats. -/
def bnbWorld : World :=
  { chain := ((({} : Chain).fund fundScript 5000 1).1.fund fundScript 1120 2).1, now := 1700000000 }
def bnbOn : Wallet × Online × Result Unit := alice1.goOnline bnbWorld
/-- Alice without her mnemonic: a watch-only wallet. -/
def wo : Wallet := { alice2 with keys := alice2.keys.withoutMnemonic }
/-- The TXID of a begin's PSBT. -/
def txidOf (r : Result (Wallet × Psbt)) : Result Txid := r.map (·.2.txid)
/-- The types of a wallet's pending vanilla transactions. -/
def pendingTypes (w : Wallet) : List WalletTransactionType := w.listPendingVanillaTxs.map (·.2)
/-- The types of a wallet's vanilla transaction rows. -/
def rowTypes (w : Wallet) : List WalletTransactionType := w.db.walletTransactions.map (·.type)

/-! ## send_btc_begin -/

-- online first, then the fee rate, then the recipient's dust limit, then the coin selection
#guard txidOf (alice1.sendBtcBegin world0 onl payee 1000 1) == .error .offline
#guard txidOf (alice2.sendBtcBegin world0 ⟨0⟩ payee 1000 1) == .error .cannotChangeOnline
#guard txidOf (alice2.sendBtcBegin world0 onl payee 1000 0)
  == .error (.invalidFeeRate "value under minimum 1")
#guard txidOf (alice2.sendBtcBegin world0 onl payee 1000 Bound.u64)
  == .error (.invalidFeeRate "value overflows")
#guard txidOf (alice2.sendBtcBegin world0 onl payee 0 1) == .error .outputBelowDustLimit
#guard txidOf (alice2.sendBtcBegin world0 onl payee 293 1) == .error .outputBelowDustLimit
#guard (alice2.sendBtcBegin world0 onl payee 294 1).map (·.2.tx.outputs.length) == .ok 2
#guard txidOf (alice2.sendBtcBegin world0 onl payee 200000 1)
  == .error (.insufficientBitcoins 200112 100000)
-- each check before the next: online, fee rate, address, dust limit
#guard txidOf (alice1.sendBtcBegin world0 onl "zz" 0 0) == .error .offline
#guard txidOf (alice2.sendBtcBegin world0 onl "zz" 0 0)
  == .error (.invalidFeeRate "value under minimum 1")
#guard txidOf (alice2.sendBtcBegin world0 onl "zz" 0 1) == .error (.invalidAddress "base58 error")
-- dust limits of external scripts named by their kind
#guard [("wsh:" ++ "".pushn '0' 64, 330), ("tr:" ++ "".pushn '0' 64, 330),
    ("pkh:" ++ "".pushn '0' 40, 546), ("sh:" ++ "".pushn '0' 40, 540), ("zz", 294)].all
  fun (t, d) => dustLimit (.other t) == d

/-- A send begin that reserves its inputs. -/
def sb : Wallet × Psbt := (alice2.sendBtcBegin later onl payee 1000 1).toOption.get!
#guard sb.1.db.reservedVanilla == sb.2.tx.inputs.map (·.prevout)
#guard pendingTypes sb.1 == [.sendBtc]
#guard sb.1.btcBalance.vanilla == ⟨100000, 100000, 0⟩
#guard lastOp sb.1 == later.now
/-- The same begin as a dry run: nothing reserved, no row, no backup required, the same PSBT. -/
def sbDry : Wallet × Psbt :=
  (alice2.sendBtcBegin later onl payee 1000 1 (dryRun := true)).toOption.get!
#guard sbDry.1.db.reserved == [] && sbDry.1.db.walletTransactions == []
#guard lastOp sbDry.1 == lastOp alice2 && sbDry.2.txid == sb.2.txid
-- a begin needs no keys
#guard (wo.sendBtcBegin world0 onl payee 1000 1).isOk

-- concurrent begins pick disjoint inputs, until none is left
def tb1 : Wallet × Psbt := (t0.sendBtcBegin tri tOn payee 1000 1).toOption.get!
def tb2 : Wallet × Psbt := (tb1.1.sendBtcBegin tri tOn payee 1000 1).toOption.get!
def tb3 : Wallet × Psbt := (tb2.1.sendBtcBegin tri tOn payee 1000 1).toOption.get!
#guard tb1.2.tx.inputs.all fun i => !tb2.2.tx.inputs.contains i
#guard pendingTypes tb2.1 == [.sendBtc, .sendBtc]
#guard txidOf (tb3.1.sendBtcBegin tri tOn payee 1000 1) == .error (.insufficientBitcoins 1054 0)

-- branch and bound: an exact match spends the 1 120-sat UTXO alone, without change, and takes no
-- change address; a larger payment spends the 5 000-sat one with change; the total falls short
def bnbSend (amount : Nat) : Result (Wallet × Psbt) :=
  bnbOn.1.sendBtcBegin bnbWorld bnbOn.2.1 payee amount 1
#guard (bnbSend 1000).map (fun (w, p) => (p.tx.inputs.length, p.tx.outputs.length, w.vanillaNext))
  == .ok (1, 1, bnbOn.1.vanillaNext)
#guard (bnbSend 1000).map (fun (_, p) => p.tx.inputs.map (bnbWorld.chain.output? ·.prevout))
  == .ok [some ⟨1120, fundScript⟩]
#guard (bnbSend 2000).map (fun (_, p) => (p.tx.inputs.map (bnbWorld.chain.output? ·.prevout),
    p.tx.outputs.length)) == .ok ([some ⟨5000, fundScript⟩], 2)
#guard txidOf (bnbSend 6000) == .error (.insufficientBitcoins 6170 6120)
-- the cost of change bounds a match: the 1 120-sat UTXO's excess over the target of 977 sats
-- equals it, over that of 976 sats exceeds it
#guard (bnbSend 977).map (fun (_, p) => (p.tx.inputs.map (bnbWorld.chain.output? ·.prevout),
    p.tx.outputs.length)) == .ok ([some ⟨1120, fundScript⟩], 1)
#guard (bnbSend 976).map (fun (_, p) => (p.tx.inputs.map (bnbWorld.chain.output? ·.prevout),
    p.tx.outputs.length)) == .ok ([some ⟨5000, fundScript⟩], 2)

-- BDK builds version 2 transactions: an unconfirmed output of a version 3 one (BIP 431) is left
-- out of a send's selection and of a drain, one of version 2 is spent
def unconfirmedFunding (version : UInt32) : World :=
  { chain := { mempool := [{ inputs := [], outputs := [⟨30000, fundScript⟩], version }] }
    now := 1700000000 }
def fundedOn (version : UInt32) : Wallet × Online × Result Unit :=
  alice1.goOnline (unconfirmedFunding version)
#guard [3, 2].map (fun v => txidOf ((fundedOn v).1.sendBtcBegin (unconfirmedFunding v)
    (fundedOn v).2.1 payee 1000 1) |>.toOption.isSome) == [false, true]
#guard txidOf ((fundedOn 3).1.sendBtcBegin (unconfirmedFunding 3) (fundedOn 3).2.1 payee 1000 1)
  == .error (.insufficientBitcoins 1054 0)
#guard [3, 2].map (fun v => txidOf ((fundedOn v).1.drainToBegin (unconfirmedFunding v)
    (fundedOn v).2.1 payee 1) |>.toOption.isSome) == [false, true]

-- the change takes vanilla #0 with vanilla reuse, else the next vanilla address
def reuser : Wallet := { alice2 with data := { alice2.data with addressReuseVanilla := true } }
#guard (reuser.sendBtcBegin world0 onl payee 1000 1).map (·.2.tx.outputs.getLast?.map (·.script))
  == .ok (some (alice2.vanillaScript 0))
#guard (alice2.sendBtcBegin world0 onl payee 1000 1).map
  (fun (w, p) => (p.tx.outputs.getLast?.map (·.script), w.vanillaNext))
  == .ok (some (alice2.vanillaScript alice2.vanillaNext), alice2.vanillaNext + 1)

-- an aborted begin frees its inputs for the next one
#guard ((sb.1.abortPendingVanillaTx sb.2.txid later.now).toOption.get!.sendBtcBegin later onl
  payee 1000 1).map (·.2.tx.inputs) == .ok sb.2.tx.inputs

-- a send and a create-UTXOs begun together; ending the send leaves the other pending
def cu : Wallet × Psbt :=
  (tb1.1.createUtxosBegin tri tOn false (num := some 1) (feeRate := 1)).toOption.get!
#guard pendingTypes cu.1 == [.sendBtc, .createUtxos]
#guard (cu.1.sendBtcEnd tri tOn (tb1.1.signed tb1.2)).map (pendingTypes ·.1) == .ok [.createUtxos]

/-! ## send_btc_end -/

#guard (alice1.sendBtcEnd world0 onl (sb.1.signed sb.2)).map (·.2.2) == .error .offline
#guard (sb.1.sendBtcEnd world0 ⟨0⟩ (sb.1.signed sb.2)).map (·.2.2) == .error .cannotChangeOnline
-- the PSBT of an RGB operation, or of another vanilla operation, is refused
#guard (burnBegun.1.sendBtcEnd w1 o (burnBegun.1.signed burnBegun.2.psbt)).map (·.2.2)
  == .error (.wrongOperation (toString burnBegun.2.txid))
#guard (pendingUtxos.1.sendBtcEnd world0 onl (pendingUtxos.1.signed pendingUtxos.2)).map (·.2.2)
  == .error (.wrongOperation (toString pendingUtxos.2.txid))

/-- The end of `sb`. -/
def sbEnd : Wallet × World × Txid := (sb.1.sendBtcEnd later onl (sb.1.signed sb.2)).toOption.get!
#guard sbEnd.2.2 == sb.2.txid && (sbEnd.2.1.chain.findTx? sb.2.txid).isSome
#guard sbEnd.1.db.reserved == [] && pendingTypes sbEnd.1 == [] && rowTypes sbEnd.1 == [.sendBtc]
#guard lastOp sbEnd.1 == later.now
-- a dry-run begin's end adds its row
#guard (sbDry.1.sendBtcEnd later onl (sbDry.1.signed sbDry.2)).map
  (fun (w, _) => (rowTypes w, w.db.reserved)) == .ok ([.sendBtc], [])
-- ended twice: the second end finds the transaction known, one row
#guard (sbEnd.1.sendBtcEnd sbEnd.2.1 onl (sb.1.signed sb.2)).map (fun (w, _, t) => (t, rowTypes w))
  == .ok (sb.2.txid, [.sendBtc])
-- a dry-run create-UTXOs PSBT ended as a send: its row is a send's, its colored outputs exist
def cuDry : Wallet × Psbt :=
  (alice2.createUtxosBegin world0 onl false (feeRate := 1) (dryRun := true)).toOption.get!
#guard (cuDry.1.sendBtcEnd world0 onl (cuDry.1.signed cuDry.2)).map
  (fun (w, _) => (rowTypes w, (w.db.txos.filter (·.exists_)).length)) == .ok ([.sendBtc], 5)
-- a payment to the wallet's own colored address registers that output
#guard (alice3.sendBtc world1 onl (alice3.addressOf (alice3.coloredScript 7)) 1000 1).map
  (fun (w, _, t) => (w.db.txo? ⟨t, 0⟩).map (·.exists_)) == .ok (some true)

/-! ## send_btc -/

#guard (alice2.sendBtc world0 onl payee 1000 1).map (fun (w, _) =>
  (pendingTypes w, rowTypes w)) == .ok ([], [.sendBtc])
#guard ((alice2.sendBtc world0 onl payee 1000 1).toOption.get!.1.abortPendingVanillaTx
  (alice2.sendBtc world0 onl payee 1000 1).toOption.get!.2.2 world0.now).map (·.vanillaNext)
  == .error .cannotAbortPendingVanillaTx
#guard (wo.sendBtc world0 ⟨0⟩ payee 1000 1).map (·.2.2) == .error .watchOnly
/-- The script of Bob's witness receive. -/
def witScript : Script :=
  ((scriptBufFromRecipientId TransferScenario.witRecv.2.recipientId).toOption.join).get!
-- Bob paying his own witness receive's script: the end registers no output before the broadcast,
-- so the new UTXO is the receive's pending payment and its script is dropped
#guard (TransferScenario.witRecv.1.sendBtc TransferScenario.world2 TransferScenario.bobO
    (TransferScenario.witRecv.1.addressOf witScript) 1000 1).map (fun (w, _, t) =>
  ((w.db.txos.find? (·.outpoint.txid == t)).map (·.pendingWitness),
    w.db.pendingWitnessScripts.contains witScript)) == .ok (some true, false)

/-! ## drain_to_begin -/

#guard txidOf (alice1.drainToBegin world0 onl payee 1) == .error .offline
#guard txidOf (alice2.drainToBegin world0 ⟨0⟩ payee 1) == .error .cannotChangeOnline
#guard txidOf (alice2.drainToBegin world0 onl payee 0)
  == .error (.invalidFeeRate "value under minimum 1")
#guard txidOf (alice2.drainToBegin world0 onl payee Bound.u64)
  == .error (.invalidFeeRate "value overflows")
-- nothing to drain; inputs that do not pay the fee; an output below dust
def emptyOn : Wallet × Online × Result Unit := alice1.goOnline { world0 with chain := {} }
-- the recipient's dust limit before the coin selection
#guard txidOf (emptyOn.1.sendBtcBegin { world0 with chain := {} } emptyOn.2.1 payee 293 1)
  == .error .outputBelowDustLimit
#guard txidOf (emptyOn.1.drainToBegin { world0 with chain := {} } emptyOn.2.1 payee 2)
  == .error (.insufficientBitcoins 22 0)
#guard txidOf (alice2.drainToBegin world0 onl payee 1450)
  == .error (.insufficientBitcoins 100050 100000)
#guard txidOf (alice2.drainToBegin world0 onl payee 891) == .error (.insufficientBitcoins 294 208)

-- a drain reserves every input; a send finds none until it is aborted
def d1 : Wallet × Psbt := (t0.drainToBegin tri tOn payee 1).toOption.get!
#guard d1.2.tx.inputs.length == 3 && d1.1.db.reservedVanilla.length == 3
#guard pendingTypes d1.1 == [.drain]
#guard txidOf (d1.1.sendBtcBegin tri tOn payee 1000 1) == .error (.insufficientBitcoins 1054 0)
#guard ((d1.1.abortPendingVanillaTx d1.2.txid tri.now).toOption.get!.sendBtcBegin tri tOn payee
  1000 1).isOk

-- a drain spends inputs reserved by another begin; the reservation index refuses reserving them
#guard (tb1.1.drainToBegin tri tOn payee 1 (dryRun := true)).map
  (fun (_, p) => tb1.2.tx.inputs.all fun i => p.tx.inputs.any (·.prevout == i.prevout)) == .ok true
#guard txidOf (tb1.1.drainToBegin tri tOn payee 1) == .error (.database reservedTxoTaken)
#guard txidOf (burnBegun.1.drainToBegin w1 o payee 1) == .error (.database reservedTxoTaken)
-- a drain begun first reserves the colored UTXOs too, which RGB begins may still select: a begin
-- that reserves its inputs is refused by the index, a dry run is not, and the end of a dry-run
-- send, saving its rows, is refused too
def drainFirst : Wallet × Psbt := (a2.drainToBegin w1 o payee 1).toOption.get!
#guard (drainFirst.1.burnBegin w1 o inf 40).map (·.2.txid) == .error (.database reservedTxoTaken)
#guard (drainFirst.1.burnBegin w1 o inf 40 (dryRun := true)).isOk
def drainAlice : Wallet × Psbt :=
  (TransferScenario.alice5.drainToBegin TransferScenario.world2 TransferScenario.aliceO payee 1
    ).toOption.get!
def sendOverDrain : Wallet × SendBeginResult :=
  (drainAlice.1.sendBegin TransferScenario.world2 TransferScenario.aliceO
    [(usdt, [TransferScenario.toBob])] false 1 1 (TransferScenario.world2.now + 3600)
    (dryRun := true)).toOption.get!
#guard (sendOverDrain.1.sendEnd TransferScenario.world2 TransferScenario.aliceO
  (sendOverDrain.1.signed sendOverDrain.2.psbt)).map (·.2.2) == .error (.database reservedTxoTaken)
-- only a reserving begin makes a backup required
#guard (alice2.drainToBegin later onl payee 1 (dryRun := true)).map (lastOp ·.1)
  == .ok (lastOp alice2)
#guard (alice2.drainToBegin later onl payee 1).map (lastOp ·.1) == .ok later.now
-- the all-in-one call checks the keys first
#guard (wo.drainTo world0 ⟨0⟩ payee 1).map (·.2.2) == .error .watchOnly

/-! ## drain_to_end -/

#guard (alice1.drainToEnd tri tOn (d1.1.signed d1.2)).map (·.2.2) == .error .offline
#guard (d1.1.drainToEnd tri ⟨0⟩ (d1.1.signed d1.2)).map (·.2.2) == .error .cannotChangeOnline
#guard (burnBegun.1.drainToEnd w1 o (burnBegun.1.signed burnBegun.2.psbt)).map (·.2.2)
  == .error (.wrongOperation (toString burnBegun.2.txid))
#guard (tb1.1.drainToEnd tri tOn (tb1.1.signed tb1.2)).map (·.2.2)
  == .error (.wrongOperation (toString tb1.2.txid))
-- after a drain nothing is pending and nothing is left unspent
def d1End : Wallet × World × Txid := (d1.1.drainToEnd tri tOn (d1.1.signed d1.2)).toOption.get!
#guard pendingTypes d1End.1 == [] && d1End.1.listUnspents == []
-- a drain over another begin's inputs leaves that begin pending, and its end then fails
def overB1 : Wallet × World × Txid :=
  (tb1.1.drainToEnd tri tOn
    (tb1.1.signed (tb1.1.drainToBegin tri tOn payee 1 (dryRun := true)).toOption.get!.2)
    ).toOption.get!
#guard pendingTypes overB1.1 == [.sendBtc]
#guard (overB1.1.sendBtcEnd overB1.2.1 tOn (tb1.1.signed tb1.2)).map (·.2.2)
  matches .error (.failedBroadcast _)
#guard (overB1.1.abortPendingVanillaTx tb1.2.txid tri.now).map pendingTypes == .ok []
-- a drain over a begun burn's inputs drops their colored reservations; the burn's end then fails
def overBurn : Wallet × World × Txid :=
  (burnBegun.1.drainToEnd w1 o (burnBegun.1.signed (burnBegun.1.drainToBegin w1 o payee 1
    (dryRun := true)).toOption.get!.2)).toOption.get!
#guard overBurn.1.db.reservedColored == []
#guard (overBurn.1.burnEnd overBurn.2.1 o (burnBegun.1.signed burnBegun.2.psbt)).map (·.2.2)
  matches .error (.failedBroadcast _)
-- the burn's inputs are spent: its pending outgoing amount exceeds what the asset has left, and
-- the balance panics
#guard overBurn.1.assetBalance inf ==
  .error (.internal "pending outgoing cannot exceed available balance")
-- a drain spends a witness receive's pending output at its value on chain
def bobDrain : Wallet × World × Txid :=
  (TransferScenario.bobWit.1.drainTo TransferScenario.witWorld TransferScenario.bobO payee 1
    ).toOption.get!
#guard ((bobDrain.2.1.chain.findTx? bobDrain.2.2).map (·.outputs.map (·.value)))
  == some [50213]
#guard bobDrain.1.listUnspents == []

/-! ## list_transactions -/

/-- Type, received, sent, fee and confirmation height of each transaction listed after a sync. -/
def listed (w : Wallet) (world : World) (o : Online) :
    List (TransactionType × Nat × Nat × Nat × Option Nat) :=
  (((w.listTransactionsWithSync world (some o) false).map (·.2)).toOption.getD []).map fun t =>
    (t.transactionType, t.received, t.sent, t.fee, t.confirmationTime.map (·.height))

-- a funding transaction without inputs pays no fee
#guard listed alice2 world0 onl == [(.incoming, 100000, 0, 0, some 1)]
-- confirmed transactions by height: a send mined after two other fundings lists first, the
-- funding it spends last
def triSent : Wallet × World × Txid := (t0.sendBtc tri tOn payee 1000 1).toOption.get!
#guard listed triSent.1 { triSent.2.1 with chain := triSent.2.1.chain.mine } tOn
  == [(.sendBtc, 28845, 30000, 155, some 4), (.incoming, 30000, 0, 0, some 3),
      (.incoming, 30000, 0, 0, some 2), (.incoming, 30000, 0, 0, some 1)]
-- newest first: an unconfirmed transaction has no confirmation time
#guard listed alice3 created.2.1 onl
  == [(.createUtxos, 99673, 100000, 327, none), (.incoming, 100000, 0, 0, some 1)]
#guard (alice3.listTransactionsWithSync world1 (some onl) false).map (·.2.map (·.confirmationTime))
  == .ok [some ⟨2, (world1.chain.blocks[1]?.map (·.timestamp)).getD 0⟩,
      some ⟨1, (world1.chain.blocks[0]?.map (·.timestamp)).getD 0⟩]
-- an RGB send, a send-BTC and a drain by their rows
#guard listed TransferScenario.aliceDone.1 TransferScenario.world3 TransferScenario.aliceO
  == [(.rgbSend, 1787, 2000, 213, some 5), (.createUtxos, 99673, 100000, 327, some 2),
      (.incoming, 100000, 0, 0, some 1)]
#guard listed sbEnd.1 sbEnd.2.1 onl
  == [(.sendBtc, 98845, 100000, 155, none), (.incoming, 100000, 0, 0, some 1)]
#guard (listed d1End.1 d1End.2.1 tOn).map (·.1)
  == [.drain, .incoming, .incoming, .incoming]
-- a witness receive's transaction pays the receiver: an RGB send by its batch transfer
#guard listed TransferScenario.bobWitDone.1 TransferScenario.witWorld TransferScenario.bobO
  == [(.rgbSend, 1000, 0, 256, some 5), (.createUtxos, 49673, 50000, 327, some 4),
      (.incoming, 50000, 0, 0, some 3)]
-- a blind receive's transaction neither pays nor spends the receiver's scripts: not listed
#guard (listed TransferScenario.bobDone.1 TransferScenario.world3 TransferScenario.bobO).map
  (·.1)
  == [.createUtxos, .incoming]
-- a coinbase pays no fee
#guard listed cbAddr.2 { world0 with chain := cbMined.1 } onl
  == [(.incoming, 50000, 0, 0, some 2), (.incoming, 100000, 0, 0, some 1)]

/-! ## inspect_psbt -/

/-- The PSBT of the pending create-UTXOs: each input with the output it spends. -/
def cuPsbt : Psbt := pendingUtxos.2
def cuSeen : PsbtInspection := (alice2.inspectPsbt (.ok cuPsbt)).toOption.get!
-- its input and its six outputs are Alice's: five colored ones, then the vanilla change
#guard cuSeen.txid == pendingUtxos.2.txid
#guard cuSeen.inputs.map (fun i => (i.outpoint, i.amountSat, i.isMine))
  == [((pendingUtxos.2.tx.inputs.headD default).prevout, 100000, true)]
#guard cuSeen.outputs.map (fun o => (o.amountSat, o.isOpReturn, o.isMine, o.address.isSome))
  == (List.replicate 5 (1000, false, true, true)) ++ [(94673, false, true, true)]
-- the size is that of the unsigned transaction: one input and six P2TR outputs, no witness
#guard (cuSeen.totalInputSat, cuSeen.totalOutputSat, cuSeen.feeSat, cuSeen.signatureCount,
  cuSeen.sizeVbytes) == (100000, 99673, 327, 0, 309)
-- another wallet owns none of them
#guard (TransferScenario.bob1.inspectPsbt (.ok cuPsbt)).map
  (fun i => i.inputs.any (·.isMine) || i.outputs.any (·.isMine)) == .ok false
-- an RGB send's PSBT: its OP_RETURN output first, without an address
#guard (TransferScenario.alice5.inspectPsbt (.ok TransferScenario.begun.2.psbt)).map
    (·.outputs.map fun o =>
    (o.address.isSome, o.amountSat, o.isOpReturn, o.isMine))
  == .ok [(false, 0, true, false), (true, 1787, false, true)]
-- the text must parse, then every input must carry the output it spends
#guard (alice2.inspectPsbt (.error psbtParseError)).map (·.txid)
  == .error (.invalidPsbt psbtParseError)
#guard (alice2.inspectPsbt (.ok { cuPsbt with inputs := [{}] })).map (·.txid)
  == .error (.psbtInspection "cannot inspect non-segwit PSBT")
-- signatures of every input are counted, refused past the `u16` bound after the input checks
def sig : TxSig := { script := fundScript, msg := default, ty := 0 }
def signedBy (n m : Nat) (spent : Option TxOut := some ⟨100000, fundScript⟩) : Psbt :=
  { cuPsbt with inputs := [{ witnessUtxo := spent, partialSigs := List.replicate n sig
                             tapScriptSigs := List.replicate m sig }] }
#guard (alice2.inspectPsbt (.ok (signedBy 1 0))).map (·.signatureCount) == .ok 1
#guard (alice2.inspectPsbt (.ok (signedBy 40000 25535))).map (·.signatureCount) == .ok 65535
#guard (alice2.inspectPsbt (.ok (signedBy 40000 25536))).map (·.signatureCount)
  == .error .tooManySignaturesInPsbt
#guard (alice2.inspectPsbt (.ok (signedBy 65536 0 none))).map (·.signatureCount)
  == .error (.psbtInspection "cannot inspect non-segwit PSBT")
-- the fee is 0 when the outputs hold more than the inputs
#guard (alice2.inspectPsbt (.ok (signedBy 0 0 (some ⟨1000, fundScript⟩)))).map (·.feeSat)
  == .ok 0
/-- The create-UTXOs PSBT with three inputs carrying `ins`. -/
def threeIns (ins : List PsbtInput) : Psbt :=
  let i := cuPsbt.tx.inputs.headD default
  { cuPsbt with tx := { cuPsbt.tx with inputs := [0, 1, 2].map fun v =>
      { i with prevout := { i.prevout with vout := v } } }, inputs := ins }
-- the second input's signatures count too
#guard (alice2.inspectPsbt (.ok (threeIns [{ witnessUtxo := some ⟨1, fundScript⟩ },
    { witnessUtxo := some ⟨1, fundScript⟩, partialSigs := [sig, sig] },
    { witnessUtxo := some ⟨1, fundScript⟩, tapScriptSigs := [sig] }]))).map (·.signatureCount)
  == .ok 3
-- a total past `u64::MAX` is rgb-lib's panic, the inputs' before a later input's check
def maxSats : TxOut := ⟨0xFFFFFFFFFFFFFFFF, fundScript⟩
#guard (alice2.inspectPsbt (.ok (threeIns [{ witnessUtxo := some maxSats },
    { witnessUtxo := some ⟨1, fundScript⟩ }, {}]))).map (·.txid)
  == .error (.internal "should never overflow")
#guard (alice2.inspectPsbt (.ok { cuPsbt with tx := { cuPsbt.tx with
    outputs := cuPsbt.tx.outputs.map fun o => { o with value := maxSats.value } } })).map (·.txid)
  == .error (.internal "should never overflow")

-- every wallet state of this file keeps the wallet invariants but the one where a drain spent
-- a begun burn's inputs, whose balance panics
#guard brokenStates scenario_wallets% == [("overBurn", ["balances"])]
-- every consignment a wallet of this file sent validates as its receiver checks it
#guard refusedSentIn scenario_worlds% == []

end Rgb.Examples.VanillaScenario
