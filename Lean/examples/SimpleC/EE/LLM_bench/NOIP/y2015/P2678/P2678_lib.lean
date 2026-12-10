import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface
import AUXLib.MonotonicList

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

def RockChain (rocks : List Int) (d upto : Int) (chain : List Int) : Prop :=
  chain ≠ [] ∧ Znth 0 chain 0 = 0 ∧ Forall (fun r => 0 ≤ r ∧ r < upto) chain ∧ mono_inc chain ∧
  (∀ t, (0 ≤ t ∧ t < Zlength chain - 1) →
    d ≤ Znth (Znth (t+1) chain 0) rocks 0 - Znth (Znth t chain 0) rocks 0)
def CanJump (rocks : List Int) (budget d : Int) : Prop :=
  ∃ chain, RockChain rocks d (Zlength rocks) chain ∧ 2 ≤ Zlength chain ∧
    Znth (Zlength chain - 1) chain 0 = Zlength rocks - 1 ∧ Zlength rocks - Zlength chain ≤ budget
def JumpOptimum (rocks : List Int) (budget answer : Int) : Prop :=
  max_value_of_subset (· ≤ ·) (fun d : Int => 0 ≤ d ∧ CanJump rocks budget d) (fun d : Int => d) answer
def EarliestLongestChain (rocks : List Int) (d upto last removed : Int) : Prop :=
  ∃ chosen, RockChain rocks d upto chosen ∧ Zlength chosen = upto - removed ∧
    last = Znth (Znth (Zlength chosen - 1) chosen 0) rocks 0 ∧
    (∀ other, RockChain rocks d upto other → Zlength other ≤ Zlength chosen ∧
      (Zlength other = Zlength chosen → last ≤ Znth (Znth (Zlength other - 1) other 0) rocks 0))

end
end SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib
