import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface
import SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

open SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib
def EquivalentMoney (a b : List Int) : Prop :=
  ∀ amount, 0 ≤ amount → (ReachableAmount a amount ↔ ReachableAmount b amount)
def MinimumMoneyTypes (coins : List Int) (answer : Int) : Prop :=
  min_value_of_subset (· ≤ ·)
    (fun basis : List Int => Forall (fun c => 0 < c) basis ∧ EquivalentMoney coins basis)
    (fun basis : List Int => Zlength basis) answer

end
end SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib
