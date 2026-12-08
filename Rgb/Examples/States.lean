import Lean
import Rgb.Lib.Invariants

/-!
# The wallet states and worlds of a scenario file

`scenario_wallets%` and `scenario_worlds%` gather every wallet state and world the definitions of
the current file hold, each with its definition's name, so that one check per file covers them all
(`Lib.Invariants`).
-/

namespace Rgb.Examples

open Lean Elab Term Meta
open Rgb.Lib

/-- The wallet and world states a value holds. -/
class ScenarioStates (α : Type) where
  wallets : α → List Wallet
  worlds : α → List World

instance (priority := low) {α : Type} : ScenarioStates α := ⟨fun _ => [], fun _ => []⟩
instance : ScenarioStates Wallet := ⟨fun w => [w], fun _ => []⟩
instance : ScenarioStates World := ⟨fun _ => [], fun w => [w]⟩
instance {α β : Type} [ScenarioStates α] [ScenarioStates β] : ScenarioStates (α × β) :=
  ⟨fun p => ScenarioStates.wallets p.1 ++ ScenarioStates.wallets p.2,
   fun p => ScenarioStates.worlds p.1 ++ ScenarioStates.worlds p.2⟩
instance {α : Type} [ScenarioStates α] : ScenarioStates (Option α) :=
  ⟨fun o => o.toList.flatMap ScenarioStates.wallets,
   fun o => o.toList.flatMap ScenarioStates.worlds⟩
instance {ε α : Type} [ScenarioStates α] : ScenarioStates (Except ε α) :=
  ⟨fun | .ok a => ScenarioStates.wallets a | .error _ => [],
   fun | .ok a => ScenarioStates.worlds a | .error _ => []⟩
instance {α : Type} [ScenarioStates α] : ScenarioStates (List α) :=
  ⟨fun l => l.flatMap ScenarioStates.wallets, fun l => l.flatMap ScenarioStates.worlds⟩

/-- The states of type `ty` the definitions of the current file hold, through `field` of
`ScenarioStates`, each with its definition's name; types naming a wallet, a world or a
`Multisig.Group` are looked into, abbreviations unfolded. -/
def scenarioStates (field : Lean.Name) (ty : Term) : TermElabM Expr := do
  let env ← getEnv
  let holds (e : Expr) : Bool := (e.find? fun x =>
    x.isConstOf ``Rgb.Lib.Wallet || x.isConstOf ``Rgb.Lib.World ||
      x.isConstOf `Rgb.Lib.Multisig.Group).isSome
  let mut items : Array Term := #[]
  let decls := env.constants.map₂.toList.toArray.qsort fun a b => a.1.toString < b.1.toString
  for (n, ci) in decls do
    let .defnInfo d := ci | continue
    if n.isInternal || !d.levelParams.isEmpty || isInstanceCore env n then continue
    let t ← withTransparency .reducible <| reduce d.type (skipTypes := false)
    if t.isForall || !holds t then continue
    items := items.push (← `(($(quote n.getString!), $(mkCIdent field) $(mkCIdent n))))
  let stx ← `((([$items,*] : List (String × List $ty)).flatMap fun (n, xs) => xs.map (n, ·)))
  elabTerm stx none

/-- Every wallet state the definitions of the current file hold, with its definition's name. -/
elab "scenario_wallets%" : term => do
  scenarioStates ``ScenarioStates.wallets (← `(Rgb.Lib.Wallet))

/-- Every world the definitions of the current file hold, with its definition's name. -/
elab "scenario_worlds%" : term => do
  scenarioStates ``ScenarioStates.worlds (← `(Rgb.Lib.World))

/-- The named wallet states that break an invariant, with the invariants they break. -/
def brokenStates (states : List (String × Wallet)) : List (String × List String) :=
  states.filterMap fun (n, w) => match w.broken with
    | [] => none
    | b => some (n, b)

/-- The named worlds holding a sent consignment its receiver refuses, with those consignments. -/
def refusedSentIn (worlds : List (String × World)) :
    List (String × List (String × Txid × String)) :=
  worlds.filterMap fun (n, w) => match w.refusedSent with
    | [] => none
    | r => some (n, r)

end Rgb.Examples
