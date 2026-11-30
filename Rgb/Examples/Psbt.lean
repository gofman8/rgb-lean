import Rgb.Ops.Witness
import Rgb.Examples.Validation

/-!
# PSBT coloring scenarios
-/

namespace Rgb.Examples.PsbtScenario

open Rgb Rgb.Schemas Rgb.Examples.NiaValidation

def base : RgbPsbt := { tx := mkTx [utxoA] [⟨9000, .p2wpkh "issuer"⟩] }

-- a transition pushed twice is added once
#guard ((base.pushTransitions [t1, t1]).map (·.2)) == .ok 1
-- two transitions spending the same opout: a double spend, nothing is pushed
#guard ((base.pushTransitions [t1, t1b]).map (·.2)) matches .error .doubleSpend
-- two copies of one transition signed by different keys do not merge, in one push or two
def signedBy (k : String) : Transition := { t1 with signature := some (Signature.sign k default) }
#guard (signedBy "k1").id == (signedBy "k2").id
#guard ((base.pushTransitions [signedBy "k1", signedBy "k2"]).map (·.2))
  == .error (.unrelatedTransitions t1.id t1.id (.signatureMismatch t1.id))
#guard (((base.pushTransitions [signedBy "k1"]).bind (·.1.pushTransitions [signedBy "k2"])).map
  (·.2)) == .error (.unrelatedTransitions t1.id t1.id (.signatureMismatch t1.id))
-- a signed copy merges with an unsigned one, which stays as it is
#guard (((base.pushTransitions [t1]).bind (·.1.pushTransitions [signedBy "k1"])).map
  fun (p, n) => (p.transitions.map (·.2.signature), n)) == .ok ([none], 0)
-- with no OP_RETURN output, the host is a new output at index 0
#guard base.setOpretHost.opretHost == some 0 && base.setOpretHost.tx.outputs.length == 2
-- committing checks in rgb-psbt-utils' order: bundles, close method, host, contracts, outputs
def pushed : RgbPsbt := ((base.pushTransitions [t1]).toOption.get!).1
#guard ({ tx := base.tx } : RgbPsbt).commit matches .error .noCloseMethod
#guard pushed.commit matches .error .noCloseMethod
/-- A consumer of the issuance whose transition is absent. -/
def orphan : RgbPsbt :=
  { tx := base.tx, consumers := [(cid, OrdMap.ofList [(spendGenesis, t1.id)])] }
-- its bundle fails before the missing close method
#guard (orphan.commit.map fun _ => ()) == .error (.invalidTransitionsNumber cid 0)
#guard ({ pushed with closeMethod := some .opretFirst } : RgbPsbt).commit matches .error (.noHostOutput .opretFirst)
-- without host and contracts, the host is missed first
#guard ({ tx := base.tx, closeMethod := some .opretFirst } : RgbPsbt).commit
  matches .error (.noHostOutput .opretFirst)
#guard ({ base.setOpretHost with closeMethod := some .opretFirst } : RgbPsbt).commit
  matches .error .noContracts
-- the model flags no tapret host
#guard ({ pushed.setOpretHost with closeMethod := some .tapretFirst } : RgbPsbt).commit
  matches .error (.noHostOutput .tapretFirst)
def ready : RgbPsbt := { pushed.setOpretHost with closeMethod := some .opretFirst, mpcEntropy := some 5 }
#guard ({ ready with modifiable := true } : RgbPsbt).commit matches .error .txOutputsModifiable
-- the commitment goes into the first OP_RETURN output, which must exist and be the host
#guard ({ pushed with closeMethod := some .opretFirst, opretHost := some 0 } : RgbPsbt).commit
  matches .error (.noProperOutput .opretFirst)
/-- `pushed` with an `OP_RETURN` output after its payment. -/
def opretLast : RgbPsbt :=
  { pushed with tx := { pushed.tx with outputs := pushed.tx.outputs ++ [⟨0, .opReturn none⟩] } }
#guard ({ opretLast with closeMethod := some .opretFirst, opretHost := some 0 } : RgbPsbt).commit
  matches .error .opretProhibited
/-- `opretLast` with a second `OP_RETURN` output, before the payment. -/
def twoOpret : RgbPsbt :=
  let outputs := ⟨0, .opReturn none⟩ :: opretLast.tx.outputs
  { opretLast with tx := { opretLast.tx with outputs } }
/-- `p` committing by opret with output `h` flagged as host. -/
def hostAt (p : RgbPsbt) (h : Nat) : RgbPsbt :=
  { p with closeMethod := some .opretFirst, opretHost := some h }
-- a host on the second `OP_RETURN` output is refused; on the first, it takes the commitment
#guard (hostAt twoOpret 2).commit matches .error .opretProhibited
#guard ((hostAt twoOpret 0).commit.map (·.1.mpcCommitments)) == .ok [0]
-- a commit takes the host flag off; flagged again, the host holds the commitment and is final
def committed : RgbPsbt := (ready.commit.toOption.get!).1
#guard committed.opretHost == none && committed.mpcCommitments == [0]
#guard committed.commit matches .error (.noHostOutput .opretFirst)
#guard committed.setOpretHost.commit matches .error .finalized
/-- The witness bundle of the committed fascia. -/
def committedWb : Option WitnessBundle := ready.commit.toOption.bind (·.2.witnessBundle? cid)
-- the committed witness carries the bundle's commitment: the transfer of `t1` in it is valid
#guard committedWb.any fun wb => wb.bundle.knownTransitions.map (·.opid) == [t1.id] &&
  (validateT [wb] ((chain.resolver .bitcoinRegtest).withConsignmentTxes [wb.tx])) matches .ok _

end Rgb.Examples.PsbtScenario
