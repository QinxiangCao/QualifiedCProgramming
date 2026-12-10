import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.Interface

-- Goal-model support only; source proof lemmas remain outside this migration scope.
namespace SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib
open AUXLib MaxMinLib
open scoped CoqZ
set_option linter.unusedVariables false
noncomputable section

-- Case-local dependency from Codeforces.SpecHelpers; the rest of that library is outside this scope.
noncomputable def sum_range (lo hi : Int) (f : Int → Int) : Int :=
  SumLib.sum (fun i : Int => lo ≤ i ∧ i < hi+1) f
noncomputable def BigValue (digits : List Int) : Int :=
  sum_range 0 (Zlength digits - 1) (fun i => Znth i digits 0 * Z.pow 10 i)
noncomputable def DecimalSlice (digits : List Int) (lo hi : Int) : Int :=
  sum_range lo (hi - 1) (fun i => Znth i digits 0 * Z.pow 10 (hi - 1 - i))
noncomputable def PartitionProduct (digits : List Int) (pieces endpoint value : Int) : Prop :=
  ∃ cuts : List Int,
    Zlength cuts = pieces + 1 ∧ Znth 0 cuts 0 = 0 ∧ Znth pieces cuts 0 = endpoint ∧
    (∀ i, (0 ≤ i ∧ i < pieces) → 0 ≤ Znth i cuts 0 ∧ Znth i cuts 0 < Znth (i+1) cuts 0 ∧ Znth (i+1) cuts 0 ≤ endpoint) ∧
    value = ((SumLib.Zrange 0 pieces).map
      (fun i => DecimalSlice digits (Znth i cuts 0) (Znth (i+1) cuts 0))).foldr (· * ·) 1
noncomputable def MaximumProduct (digits : List Int) (pieces endpoint value : Int) : Prop :=
  max_value_of_subset (· ≤ ·) (PartitionProduct digits pieces endpoint) (fun v => v) value
noncomputable def PrefixMaximum (digits : List Int) (pieces endpoint value : Int) : Prop :=
  max_value_of_subset (· ≤ ·) (fun v => v = 0 ∨ PartitionProduct digits pieces endpoint v) (fun v => v) value
noncomputable def CutMaximum (digits table : List Int) (pieces endpoint next value : Int) : Prop :=
  max_value_of_subset (· ≤ ·)
    (fun v => v = 0 ∨ ∃ j, (pieces-1 ≤ j ∧ j < next) ∧
      v = BigValue (sublist (((pieces-1)*41+j)*40) (((pieces-1)*41+j)*40+40) table) * DecimalSlice digits j endpoint)
    (fun v => v) value
noncomputable def ProductTableProgress (digits table : List Int) (n pieces endpoint : Int) : Prop :=
  (∀ p e, (0 ≤ p ∧ p ≤ 7) → (0 ≤ e ∧ e ≤ 40) →
    e ≤ n → (p < pieces ∨ p = pieces ∧ e < endpoint) →
    PrefixMaximum digits p e (BigValue (sublist ((p*41+e)*40) ((p*41+e)*40+40) table))) ∧
  (∀ p e, (0 ≤ p ∧ p ≤ 7) → (0 ≤ e ∧ e ≤ 40) →
    (pieces < p ∨ p = pieces ∧ endpoint < e) →
    BigValue (sublist ((p*41+e)*40) ((p*41+e)*40+40) table) = 0)

end
end SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib
