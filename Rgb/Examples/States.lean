import Lean
import Rgb.Lib.Invariants

/-!
# The wallet states of a scenario file

`scenario_wallets%` gathers every wallet state the definitions of the current file hold, each
with its definition's name, so that one check per file covers them all (`Lib.Invariants`).
-/

namespace Rgb.Examples

open Lean Elab Term Meta
open Rgb.Lib

/-- The wallet states a value holds. -/
class WalletStates (α : Type) where
  states : α → List Wallet

instance (priority := low) {α : Type} : WalletStates α := ⟨fun _ => []⟩
instance : WalletStates Wallet := ⟨fun w => [w]⟩
instance {α β : Type} [WalletStates α] [WalletStates β] : WalletStates (α × β) :=
  ⟨fun p => WalletStates.states p.1 ++ WalletStates.states p.2⟩
instance {α : Type} [WalletStates α] : WalletStates (Option α) :=
  ⟨fun o => o.toList.flatMap WalletStates.states⟩
instance {ε α : Type} [WalletStates α] : WalletStates (Except ε α) :=
  ⟨fun | .ok a => WalletStates.states a | .error _ => []⟩
instance {α : Type} [WalletStates α] : WalletStates (List α) :=
  ⟨fun l => l.flatMap WalletStates.states⟩

/-- Every wallet state the definitions of the current file hold (types naming `Wallet` or a
`Multisig.Group`, abbreviations unfolded), each with its definition's name. -/
elab "scenario_wallets%" : term => do
  let env ← getEnv
  let holds (e : Expr) : Bool := (e.find? fun x =>
    x.isConstOf ``Rgb.Lib.Wallet || x.isConstOf `Rgb.Lib.Multisig.Group).isSome
  let mut items : Array Term := #[]
  let decls := env.constants.map₂.toList.toArray.qsort fun a b => a.1.toString < b.1.toString
  for (n, ci) in decls do
    let .defnInfo d := ci | continue
    if n.isInternal || !d.levelParams.isEmpty || isInstanceCore env n then continue
    let ty ← withTransparency .reducible <| reduce d.type (skipTypes := false)
    if ty.isForall || !holds ty then continue
    items := items.push (← `(($(quote n.getString!), WalletStates.states $(mkCIdent n))))
  let stx ← `((([$items,*] : List (String × List Rgb.Lib.Wallet)).flatMap
    fun (n, ws) => ws.map (n, ·)))
  elabTerm stx none

/-- The named wallet states that break an invariant, with the invariants they break. -/
def brokenStates (states : List (String × Wallet)) : List (String × List String) :=
  states.filterMap fun (n, w) => match w.broken with
    | [] => none
    | b => some (n, b)

end Rgb.Examples
