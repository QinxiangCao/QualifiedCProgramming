import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

def RoadCover (depths : List Int) (plan : List (Int × Int)) : Prop :=
  Forall (fun lr => (0 ≤ lr.1 ∧ lr.1 < lr.2) ∧ lr.2 ≤ Zlength depths) plan ∧
  ∀ i, (0 ≤ i ∧ i < Zlength depths) →
    Znth i depths 0 = AUXLib.sum (plan.map (fun lr => if lr.1 ≤ i ∧ i < lr.2 then 1 else 0))
def MinimumRoadDays (depths : List Int) (days : Int) : Prop :=
  min_value_of_subset (· ≤ ·) (RoadCover depths) (fun plan : List (Int × Int) => Zlength plan) days

end
end SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib
