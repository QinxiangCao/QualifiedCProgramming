import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface
import SimpleC.EE.LLM_bench.Codeforces.GraphInstances

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

open GraphLib SimpleC.EE.LLM_bench.Codeforces.GraphInstances
def GridGraph (n : Int) : ZGraph :=
  ⟨fun v => 0 ≤ v ∧ v < n*n,
   fun u v => (0 ≤ u ∧ u < n*n) ∧ (0 ≤ v ∧ v < n*n) ∧
     (v = u+n ∨ (v = u+1 ∧ Z.div u n = Z.div v n))⟩
noncomputable def Collected (n : Int) (g p q : List Int) : Int :=
  SumLib.sum (fun v : Int => 0 ≤ v ∧ v < n*n)
    (fun v => if v ∈ p ++ q then Znth v g 0 else 0)
noncomputable def TwoPathMaximum (n : Int) (g : List Int)
    (i j x y answer : Int) : Prop :=
  max_value_of_subset (· ≤ ·)
    (fun pq : List Int × List Int =>
      valid_vpath (GridGraph n) 0 pq.1 ((i-1)*n+j-1) ∧
      valid_vpath (GridGraph n) 0 pq.2 ((x-1)*n+y-1))
    (fun pq => Collected n g pq.1 pq.2) answer
noncomputable def GridTableProgress (n : Int) (g values : List Int) (upto : Int) : Prop :=
  ∀ i j x y, (0 ≤ i ∧ i ≤ n) → (0 ≤ j ∧ j ≤ n) →
    (0 ≤ x ∧ x ≤ n) → (0 ≤ y ∧ y ≤ n) →
    let slot := ((i*(n+1)+j)*(n+1)+x)*(n+1)+y
    ((i=0 ∨ j=0 ∨ x=0 ∨ y=0 ∨ i+j≠x+y ∨ upto≤slot) → Znth slot values 0 = 0) ∧
    ((1≤i ∧ 1≤j ∧ 1≤x ∧ 1≤y ∧ i+j=x+y ∧ slot<upto) →
      TwoPathMaximum n g i j x y (Znth slot values 0))

end
end SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib
