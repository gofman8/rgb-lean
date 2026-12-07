import Rgb.Examples.ProxyTransfer
import Rgb.Examples.Contracts

/-!
# What a receiver accepts

A receiver accepts an assignment of the type its invoice requests, unless the invoice requests
any, with an amount the receive amount policy accepts. A donation is accepted whatever it pays,
as refusing it would not stop it. The checks apply out of band, through a proxy and to each
transfer to a reusable invoice; a policy other than `whatever` needs a non-zero amount.
-/

namespace Rgb.Examples.ReceiveChecksScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Examples.ProxyTransferScenario

/-! ## The type and amount a receiver accepts -/

-- the amount of an assignment, and the amount an invoice requests: zero requests any amount
#guard [Assignment.fungible 100, .fungible 0, .inflationRight 500, .nonFungible, .linkRight,
    .mintRight, .any].map (·.amount?)
  == [some 100, some 0, some 500, none, none, none, none]
#guard [Assignment.fungible 100, .fungible 0, .inflationRight 500, .inflationRight 0, .nonFungible,
    .any].map (·.requestedAmount?)
  == [some 100, none, some 500, none, none, none]
/-- The three policies. -/
def policies : List ReceiveAmountPolicy := [.whatever, .exact, .atLeast]
-- 65, 66 and 67 received for 66 requested, as a fungible amount or an inflation right
#guard ([65, 66, 67].map fun n => [Assignment.fungible, .inflationRight].map fun f =>
    policies.map fun p => Wallet.receivedMatchesRequested (f 66) p (f n))
  == [[[true, false, false], [true, false, false]], [[true, true, true], [true, true, true]],
    [[true, false, true], [true, false, true]]]
-- no requested amount accepts any amount
#guard policies.all fun p => Wallet.receivedMatchesRequested (.fungible 0) p (.fungible 1)
-- another type is refused, whatever the policy and the amount
#guard policies.all fun p =>
  [(Assignment.fungible 66, Assignment.inflationRight 66), (.fungible 66, .nonFungible),
    (.inflationRight 5, .fungible 5), (.nonFungible, .fungible 1)].all fun (r, x) =>
      !Wallet.receivedMatchesRequested r p x
-- the same type without an amount is accepted
#guard Wallet.receivedMatchesRequested .nonFungible .whatever .nonFungible

/-! ## Out of band: an inflation right paying an invoice -/

open Rgb.Examples.ContractsScenario in
/-- Bob's out-of-band blind receive asking for `asked`, paid `paid` of Alice's IFA asset (donated
or not): his wallet and the transfers his handover of the consignment reports. -/
def ifaPaid (asked paid : Assignment) (donation : Bool := false) :
    Result (Wallet × List (Nat × RefreshedTransfer)) := do
  let r := received (bob1.blindReceive wInf none asked (wInf.now + 86400))
  let to : Recipient := { recipientId := r.2.recipientId, assignment := paid }
  let (a, op) ← aliceInf.1.sendBegin wInf aliceO [(ifaId, [to])] donation 1 1 (wInf.now + 3600)
  let (_, world, cs) ← a.sendEnd wInf aliceO op.txid
  let (w, _, out) ← r.1.provideOutOfBandConsignment world bobO (cs.headD default).2
  return (w, out)
/-- The statuses a handover reports. -/
def handover (r : Result (Wallet × List (Nat × RefreshedTransfer))) :
    Result (List (Option TransferStatus)) :=
  r.map fun x => x.2.map (·.2.updatedStatus)

-- an inflation right paying an invoice asking for that amount of the asset is refused
#guard handover (ifaPaid (.fungible 20) (.inflationRight 20)) == .ok [some .failed]
-- an invoice asking for any assignment accepts it
#guard handover (ifaPaid .any (.inflationRight 20)) == .ok [some .waitingBroadcast]
-- so does the first invoice when it is donated: refusing it would not stop it
def donatedRight : Result (Wallet × List (Nat × RefreshedTransfer)) :=
  ifaPaid (.fungible 20) (.inflationRight 20) true
#guard handover donatedRight == .ok [some .waitingConfirmations]
-- the transfer shows what was requested and what was received
#guard (donatedRight.bind fun x => x.1.listTransfers .anyOrNone).map
    (·.map fun t => (t.requestedAssignment, t.assignments))
  == .ok [(some (.fungible 20), [.inflationRight 20])]

/-! ## Through a proxy: the receive amount policy -/

/-- A receive of Bob through the proxy asking for 66 with policy `p`, blind or witness. -/
def ask66 (w : Wallet) (world : World) (p : ReceiveAmountPolicy) (witness : Bool) :
    Wallet × World × ReceiveData :=
  (w.receive world witness none (.fungible 66) exp [endpoint] (online := some bobO) (policy := p))
    |>.toOption.get!
/-- A proxy recipient paying `n` to a receive, with a witness output when `witness`. -/
def pay (d : ReceiveData) (n : UInt64) (witness : Bool) : Recipient :=
  { toProxy d n with witnessData := if witness then some ⟨1000, none⟩ else none }
/-- The status and policy of each of a wallet's transfers. -/
def policiesOf (w : Wallet) : Result (List (TransferStatus × Option ReceiveAmountPolicy)) :=
  (w.listTransfers .anyOrNone).map (·.map fun t => (t.status, t.receiveAmountPolicy))
/-- The status and assignments of each of a wallet's transfers. -/
def creditsOf (w : Wallet) : Result (List (TransferStatus × List Assignment)) :=
  (w.listTransfers .anyOrNone).map (·.map fun t => (t.status, t.assignments))

def exactUnder : Wallet × World × ReceiveData := ask66 bob1 wp .exact false
def exactOver : Wallet × World × ReceiveData := ask66 exactUnder.1 exactUnder.2.1 .exact true
def atLeastUnder : Wallet × World × ReceiveData :=
  ask66 exactOver.1 exactOver.2.1 .atLeast true
def begunU : Wallet × PendingOp :=
  (aliceBegin alice5 atLeastUnder.2.1 [pay exactUnder.2.2 65 false, pay exactOver.2.2 67 true,
    pay atLeastUnder.2.2 65 true]).toOption.get!
def endedU : Wallet × World × List (String × Consignment) := aliceEnd begunU atLeastUnder.2.1
def bobU : Refreshed := refreshed atLeastUnder.1 endedU.2.1 bobO
-- exact paid less (blind), exact paid more and at least paid less (witness): all refused
#guard outcomes bobU == List.replicate 3 ⟨some .failed, none⟩
-- each failed transfer shows the policy it was checked with
#guard policiesOf bobU.1
  == .ok [(.failed, some .exact), (.failed, some .exact), (.failed, some .atLeast)]
-- the send fails
#guard reported (refreshed endedU.1 bobU.2.1 aliceO) (batchOf endedU.1 begunU.2.txid)
  == some ⟨some .failed, none⟩

def exact : Wallet × World × ReceiveData := ask66 bob1 wp .exact false
def atLeastOver : Wallet × World × ReceiveData := ask66 exact.1 exact.2.1 .atLeast true
def whateverUnder : Wallet × World × ReceiveData :=
  ask66 atLeastOver.1 atLeastOver.2.1 .whatever true
def begunA : Wallet × PendingOp :=
  (aliceBegin alice5 whateverUnder.2.1 [pay exact.2.2 66 false, pay atLeastOver.2.2 67 true,
    pay whateverUnder.2.2 65 true]).toOption.get!
def endedA : Wallet × World × List (String × Consignment) := aliceEnd begunA whateverUnder.2.1
def bobA : Refreshed := refreshed whateverUnder.1 endedA.2.1 bobO
-- exact paid exactly (blind), at least paid more and whatever paid less (witness): accepted
#guard outcomes bobA == [⟨some .waitingBroadcast, none⟩, ⟨some .waitingBroadcast, none⟩,
  ⟨some .waitingConfirmations, none⟩]
def aliceA : Refreshed := refreshed endedA.1 bobA.2.1 aliceO
#guard reported aliceA (batchOf endedA.1 begunA.2.txid) == some ⟨some .waitingConfirmations, none⟩
def bobADone : Refreshed := refreshed bobA.1 (mined aliceA.2.1) bobO
-- each settles, crediting the amount sent to it
#guard creditsOf bobADone.1
  == .ok [(.settled, [.fungible 66]), (.settled, [.fungible 67]), (.settled, [.fungible 65])]
#guard bobADone.1.assetBalance usdt == .ok ⟨198, 198, 198⟩

def donated : Wallet × World × ReceiveData := ask66 bob1 wp .exact false
def begunDn : Wallet × PendingOp :=
  (alice5.sendBegin donated.2.1 aliceO [(usdt, [pay donated.2.2 65 false])] true 1 1 opExp
    (some endpoint)).toOption.get!
def endedDn : Wallet × World × List (String × Consignment) := aliceEnd begunDn donated.2.1
def bobDn : Refreshed := refreshed donated.1 endedDn.2.1 bobO
-- a donation paying less than an exact policy asks is accepted, as it is broadcast already
#guard outcomes bobDn == [⟨some .waitingConfirmations, none⟩]
#guard creditsOf (refreshed bobDn.1 (mined bobDn.2.1) bobO).1 == .ok [(.settled, [.fungible 65])]

/-! ## A reusable invoice -/

def rqE : Wallet × World × ReceiveData :=
  (bob1.blindReceive wp none (.fungible 66) exp [endpoint] (online := some bobO) (quota := 3)
    (policy := .exact)).toOption.get!
def e1 : Wallet × World × List (String × Consignment) :=
  aliceEnd (aliceBegin alice5 rqE.2.1 [toProxy rqE.2.2 66]).toOption.get! rqE.2.1
def e2 : Wallet × World × List (String × Consignment) :=
  aliceEnd (aliceBegin e1.1 e1.2.1 [toProxy rqE.2.2 67]).toOption.get! e1.2.1
def bobE : Refreshed := refreshed rqE.1 e2.2.1 bobO
-- each transfer to it is checked with its policy: 66 accepted, 67 refused
#guard outcomes bobE == [⟨some .waitingConfirmations, none⟩, ⟨some .failed, none⟩]
#guard policiesOf bobE.1 == .ok [(.waitingConfirmations, some .exact), (.failed, some .exact)]
def aliceE : Refreshed := refreshed e2.1 bobE.2.1 aliceO
def e3 : Wallet × World × List (String × Consignment) :=
  aliceEnd (aliceBegin aliceE.1 aliceE.2.1 [toProxy rqE.2.2 66]).toOption.get! aliceE.2.1
def bobE3 : Refreshed := refreshed bobE.1 e3.2.1 bobO
-- a third transfer paying 66 again is accepted: the second was refused for its amount
#guard outcomes bobE3 == [⟨none, none⟩, ⟨some .waitingConfirmations, none⟩]
#guard creditsOf (refreshed bobE3.1 (mined (refreshed e3.1 bobE3.2.1 aliceO).2.1) bobO).1
  == .ok [(.settled, [.fungible 66]), (.failed, []), (.settled, [.fungible 66])]

/-! ## A policy needs an amount -/

/-- A blind receive of Bob through the proxy asking for `a` with policy `p`. -/
def blindAsk (a : Assignment) (p : ReceiveAmountPolicy) (quota : Nat := 1)
    (online : Option Online := some bobO) : Result (Wallet × World × ReceiveData) :=
  bob1.blindReceive wp none a exp [endpoint] (online := online) (quota := quota) (policy := p)

-- a blind receive asking for any assignment with an exact policy is refused
#guard (blindAsk .any .exact).map (·.2.2) == .error .noReceiveAmount
-- so is an out-of-band witness receive with no amount and a policy needing one
#guard [(Assignment.any, ReceiveAmountPolicy.exact), (.any, .atLeast), (.fungible 0, .exact)].all
  fun (a, p) => (bob1.witnessReceive world2 none a exp (policy := p)).map (·.2.2)
    == .error .noReceiveAmount
-- the transfer of a receive keeps its policy
#guard ((blindAsk (.fungible 66) .atLeast).bind fun r => policiesOf r.1)
  == .ok [(.waitingCounterparty, some .atLeast)]
-- refused after the quota, before the blind quota and the online checks
#guard (blindAsk .any .exact 0).map (·.2.2) == .error (.invalidQuota "must be at least 1")
#guard (blindAsk .any .exact 6).map (·.2.2) == .error .noReceiveAmount
#guard (blindAsk .any .exact (online := none)).map (·.2.2) == .error .noReceiveAmount

end Rgb.Examples.ReceiveChecksScenario
