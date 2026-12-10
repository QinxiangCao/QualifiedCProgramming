import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface
import SetsClass.SetsClass

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

def card_move (a b : List Int) : Prop :=
  ∃ i j q, (0 ≤ i ∧ i < Zlength a) ∧ (0 ≤ j ∧ j < Zlength a) ∧
    (j = i + 1 ∨ i = j + 1) ∧ (0 < q ∧ q ≤ Znth i a 0) ∧
    Forall (fun v => 0 ≤ v) a ∧ Forall (fun v => 0 ≤ v) b ∧
    b = replace_Znth j (Znth j a 0 + q) (replace_Znth i (Znth i a 0 - q) a)
def counted_card_move (x y : List Int × Int) : Prop :=
  card_move x.1 y.1 ∧ y.2 = x.2 + 1
def MinimumCardMoves (a : List Int) (out : Int) : Prop :=
  min_value_of_subset (· ≤ ·)
    (fun cost : Int => ∃ b q, Zlength b = Zlength a ∧ Forall (Eq q) b ∧
      clos_refl_trans counted_card_move (a, 0) (b, cost))
    (fun cost : Int => cost) out
def prefix_imbalance_count (a : List Int) (avg k : Int) : Int :=
  AUXLib.sum ((SumLib.Zrange 1 (k+1)).map
    (fun j => if AUXLib.sum (sublist 0 j a) = j * avg then 0 else 1))

end
end SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib
