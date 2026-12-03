import SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal
import SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_proof_auto
namespace SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_proof_manual
open SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_lib
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev rules : AggregateRules := { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

theorem proof_of_median_partition_safety_wit_7 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_safety_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_safety_wit_7
  right
  intro xs ys a m b n half lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hp0 : ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_safety_wit_11 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_safety_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_safety_wit_11
  right
  intro xs ys a m b n half lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hp0 : ((half - (lo + (Z.quot (hi - lo) 2))) <= INT_MAX) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : ((INT_MIN) <= (half - (lo + (Z.quot (hi - lo) 2)))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_1
  left
  intro xs ys a m b n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  prop_apply (rules.IntArray.full_Zlength a m xs)
  prop_apply (rules.IntArray.full_Zlength b n ys)
  pureIntros
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hp0 : ((0 : Int) <= m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp1 : (m <= 100000) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp2 : ((0 : Int) <= n) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp3 : (n <= 100000) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp4 : (1 <= (m + n)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp5 : (m <= n) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp6 : (((@Zlength Int) (xs)) = m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp7 : (((@Zlength Int) (ys)) = n) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp8 : (increasing xs) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp9 : (increasing ys) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp12 : ((0 : Int) <= (Z.rem (m + n) 2)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp13 : ((Z.rem (m + n) 2) <= 1) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp14 : ((m + n) = ((2 * (Z.quot ((m + n) + 1) 2)) - (Z.rem (m + n) 2))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp15 : ((Z.quot ((m + n) + 1) 2) = (Z.quot ((m + n) + 1) 2)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp16 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp17 : ((0 : Int) <= m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp18 : ((0 : Int) <= m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp19 : (m <= m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp20 : ((0 : Int) <= (m + 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp21 : (1 <= (Z.quot ((m + n) + 1) 2)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp22 : (m <= (Z.quot ((m + n) + 1) 2)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp23 : ((Z.quot ((m + n) + 1) 2) <= n) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp24 : (SearchBounds xs ys (0 : Int) m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp25 : ((0 : Int) <= m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp26 : (m <= 100000) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp27 : ((0 : Int) <= n) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp28 : (n <= 100000) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp29 : (1 <= (m + n)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp30 : (m <= n) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp31 : (increasing xs) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp32 : (increasing ys) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  have hp34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_2
  right
  intro xs ys m n half lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hp0 : ((lo + (Z.quot (hi - lo) 2)) <= hi) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (lo <= (lo + (Z.quot (hi - lo) 2))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp2 : (((lo + (Z.quot (hi - lo) 2)) + ((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2)))) = (Z.quot ((m + n) + 1) 2)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp3 : (((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2))) <= n) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp4 : ((0 : Int) <= ((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2)))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp5 : ((lo + (Z.quot (hi - lo) 2)) <= m) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp6 : ((0 : Int) <= (lo + (Z.quot (hi - lo) 2))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_3_1 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_1
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH15_i1 := PreH15 (i) (by omega)
  try have hPreH15_i3 := PreH15 (i-1) (by omega)
  try have hPreH16_j1 := PreH16 (j) (by omega)
  try have hPreH16_j3 := PreH16 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionLeft xs ys (0 : Int) j (Znth (j - 1) ys (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (PartitionOK xs ys (0 : Int) j) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_3_2 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_2
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH16_i1 := PreH16 (i) (by omega)
  try have hPreH16_i3 := PreH16 (i-1) (by omega)
  try have hPreH17_j1 := PreH17 (j) (by omega)
  try have hPreH17_j3 := PreH17 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionLeft xs ys (0 : Int) j (Znth (j - 1) ys (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (PartitionOK xs ys (0 : Int) j) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_3_3 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_3
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH17_i1 := PreH17 (i) (by omega)
  try have hPreH17_i3 := PreH17 (i-1) (by omega)
  try have hPreH18_j1 := PreH18 (j) (by omega)
  try have hPreH18_j3 := PreH18 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionLeft xs ys i (0 : Int) (Znth (i - 1) xs (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (PartitionOK xs ys i (0 : Int)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_3_4 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_4
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH19_i1 := PreH19 (i) (by omega)
  try have hPreH19_i3 := PreH19 (i-1) (by omega)
  try have hPreH20_j1 := PreH20 (j) (by omega)
  try have hPreH20_j3 := PreH20 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (PartitionOK xs ys i j) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_3_5 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_5
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH20_i1 := PreH20 (i) (by omega)
  try have hPreH20_i3 := PreH20 (i-1) (by omega)
  try have hPreH21_j1 := PreH21 (j) (by omega)
  try have hPreH21_j3 := PreH21 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (PartitionOK xs ys i j) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_3_6 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_6
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH19_i1 := PreH19 (i) (by omega)
  try have hPreH19_i3 := PreH19 (i-1) (by omega)
  try have hPreH20_j1 := PreH20 (j) (by omega)
  try have hPreH20_j3 := PreH20 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (PartitionOK xs ys i j) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_3_7 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_3_7
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH20_i1 := PreH20 (i) (by omega)
  try have hPreH20_i3 := PreH20 (i-1) (by omega)
  try have hPreH21_j1 := PreH21 (j) (by omega)
  try have hPreH21_j3 := PreH21 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : (PartitionOK xs ys i j) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_4
  right
  intro xs ys m n half i j lo hi left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH12_i1 := PreH12 (i) (by omega)
  try have hPreH12_i3 := PreH12 (i-1) (by omega)
  try have hPreH13_j1 := PreH13 (j) (by omega)
  try have hPreH13_j3 := PreH13 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : ((i + j) < (m + n)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : ((Z.rem (m + n) 2) = (0 : Int)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_5_1 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_1
  right
  intro xs ys m n half i j lo hi left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH12_i1 := PreH12 (i) (by omega)
  try have hPreH12_i3 := PreH12 (i-1) (by omega)
  try have hPreH13_j1 := PreH13 (j) (by omega)
  try have hPreH13_j3 := PreH13 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionRight xs ys m j (Znth j ys (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_5_2 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_2
  right
  intro xs ys m n half i j lo hi left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH13_i1 := PreH13 (i) (by omega)
  try have hPreH13_i3 := PreH13 (i-1) (by omega)
  try have hPreH14_j1 := PreH14 (j) (by omega)
  try have hPreH14_j3 := PreH14 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionRight xs ys i n (Znth i xs (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_5_3 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_3
  right
  intro xs ys m n half i j lo hi left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH14_i1 := PreH14 (i) (by omega)
  try have hPreH14_i3 := PreH14 (i-1) (by omega)
  try have hPreH15_j1 := PreH15 (j) (by omega)
  try have hPreH15_j3 := PreH15 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionRight xs ys i j (Znth i xs (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_5_4 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_5_4
  right
  intro xs ys m n half i j lo hi left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH14_i1 := PreH14 (i) (by omega)
  try have hPreH14_i3 := PreH14 (i-1) (by omega)
  try have hPreH15_j1 := PreH15 (j) (by omega)
  try have hPreH15_j3 := PreH15 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (PartitionRight xs ys i j (Znth j ys (0 : Int))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_6_1 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_6_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_6_1
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH14_i1 := PreH14 (i) (by omega)
  try have hPreH14_i3 := PreH14 (i-1) (by omega)
  try have hPreH15_j1 := PreH15 (j) (by omega)
  try have hPreH15_j3 := PreH15 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : (lo <= ((@Zlength Int) (xs))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : ((0 : Int) <= (i - 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp2 : ((i - 1) <= ((@Zlength Int) (xs))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp3 : (lo <= ((i - 1) + 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp4 : (SearchBounds xs ys lo (i - 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_6_2 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_6_2
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH15_i1 := PreH15 (i) (by omega)
  try have hPreH15_i3 := PreH15 (i-1) (by omega)
  try have hPreH16_j1 := PreH16 (j) (by omega)
  try have hPreH16_j3 := PreH16 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : ((0 : Int) <= (i + 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : ((i + 1) <= ((@Zlength Int) (xs))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp2 : ((0 : Int) <= hi) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp3 : ((i + 1) <= (hi + 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp4 : (SearchBounds xs ys (i + 1) hi) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_entail_wit_6_3 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_6_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_entail_wit_6_3
  right
  intro xs ys m n half i j lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hxlen : Zlength xs=m := by assumption
  have hylen : Zlength ys=n := by assumption
  have hq : Z.quot (m+n+1) 2 = (m+n+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : Z.rem (m+n) 2 = (m+n)%2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hmid : Z.quot (hi-lo) 2 = (hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  try have hPreH17_i1 := PreH17 (i) (by omega)
  try have hPreH17_i3 := PreH17 (i-1) (by omega)
  try have hPreH18_j1 := PreH18 (j) (by omega)
  try have hPreH18_j3 := PreH18 (j-1) (by omega)
  have hhalf : (m+n+1)/2=half := by omega
  have hind1 : half-(i+1)=j-1 := by omega
  have hind2 : half-(i-1)-1=j := by omega
  have hp0 : ((0 : Int) <= (i + 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp1 : ((i + 1) <= ((@Zlength Int) (xs))) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp2 : ((0 : Int) <= hi) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp3 : ((i + 1) <= (hi + 1)) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  have hp4 : (SearchBounds xs ys (i + 1) hi) := by
    first | assumption | omega | (simp only [SearchBounds, PartitionLeft, PartitionRight, PartitionOK, hxlen, hylen, hhalf, hind1, hind2, INT_MIN, INT_MAX, eq_self, true_and, and_true, true_or, or_true, Int.add_sub_cancel, Int.sub_add_cancel, hq, hr, hmid] at * <;> (subst_vars; omega))
  entailer!

theorem proof_of_median_partition_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_return_wit_1
  right
  intro xs ys m n half lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hn := median_search_nonempty xs ys lo hi PreH26
  exfalso
  omega

theorem proof_of_median_partition_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_return_wit_2
  right
  intro xs ys m n half i j lo hi left right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  have hm := median_partition_even xs ys i j left right PreH9 PreH10 (by omega) (by omega) (by omega) (by omega) PreH32 PreH33 PreH34
  entailer!

theorem proof_of_median_partition_return_wit_3 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_partition_return_wit_3
  right
  intro xs ys m n half i j lo hi left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35
  have hm := median_partition_odd xs ys i j left PreH10 PreH11 (by omega) (by omega) (by omega) (by omega) PreH32 PreH33
  entailer!

theorem proof_of_median_two_sorted_arrays_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_two_sorted_arrays_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal.median_two_sorted_arrays_return_wit_1
  right
  intro xs ys m n retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  have hm := median_twice_swap xs ys retval PreH1
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_proof_manual
