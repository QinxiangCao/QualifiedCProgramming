import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

noncomputable def NegBaseValue (base : Int) (digits : List Int) : Int :=
  SumLib.sum (fun i : Int => 0 ≤ i ∧ i < Zlength digits)
    (fun i => Znth i digits 0 * Z.pow base i)
noncomputable def NegativeBaseRepresentation (number base : Int) (digits : List Int) : Prop :=
  digits ≠ [] ∧ Forall (fun d => 0 ≤ d ∧ d < -base) digits ∧
  NegBaseValue base digits = number ∧ (number = 0 → digits = [0]) ∧
  (number ≠ 0 → Znth (Zlength digits - 1) digits 0 ≠ 0)
def NegBaseMagnitude (number : Int) : Int :=
  if number = 0 then 0 else if 0 < number then 3 * number - 2 else -3 * number - 1

end
end SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib
