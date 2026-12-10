import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface
import SumLib.ZRect
import SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_lib

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

open SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_lib
noncomputable def BinomialRectangleCount (n m k answer : Int) : Prop :=
  answer = SumLib.sum
    (fun ij : Int × Int => (0 ≤ ij.1 ∧ ij.1 < n+1) ∧ (0 ≤ ij.2 ∧ ij.2 < m+1) ∧
      ij.2 ≤ ij.1 ∧ k ∣ LucasBinomialCoefficient ij.1 ij.2) (fun _ => 1)
noncomputable def PascalPrefixTable (limit k upto : Int) (coeff counts : List Int) : Prop :=
  ∀ r c, (0 ≤ r ∧ r ≤ limit) → (0 ≤ c ∧ c ≤ limit) →
    r * (limit + 1) + c < upto →
    Znth (r * (limit+1) + c) coeff 0 = (if c ≤ r then Z.modulo (LucasBinomialCoefficient r c) k else 0) ∧
    BinomialRectangleCount r c k (Znth (r * (limit+1) + c) counts 0)

end
end SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib
