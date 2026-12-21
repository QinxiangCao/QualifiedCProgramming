import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy_bounds
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]



set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option Elab.async false
open AUXLib CF00P089 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance cf00p089GreedyContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089GreedyArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089GreedyEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_16_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_16_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_16_1
  left
  intro values n k a blocks allone ones oc sad two sorted PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  intro state hh
  suffices hsp : ((naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values ((sad - (2 * k)) + (2 * k)) two blocks_2) ” &&
  “ (OptimizationSafetyBounds ((sad - (2 * k)) + (2 * k)) two blocks_2) ” &&
  “ (MinValue k two k) ” &&
  “ ((k - k) = (k - k)) ” &&
  “ ((sad - (2 * k)) = (((sad - (2 * k)) + (2 * k)) - (2 * k))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= k) ” &&
  “ ((0 : Int) <= (k - k)) ” &&
  “ ((k - k) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)) from hsp state hh.1
  have he : sad-2*k+2*k=sad := by omega
  have hm : MinValue k two k := by unfold MinValue; omega
  Exists blocks sorted
  rw [he]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_16_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_16_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_16_2
  left
  intro values n k a blocks allone ones oc sad two sorted PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  intro state hh
  suffices hsp : ((naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values ((sad - (2 * two)) + (2 * two)) two blocks_2) ” &&
  “ (OptimizationSafetyBounds ((sad - (2 * two)) + (2 * two)) two blocks_2) ” &&
  “ (MinValue k two two) ” &&
  “ ((k - two) = (k - two)) ” &&
  “ ((sad - (2 * two)) = (((sad - (2 * two)) + (2 * two)) - (2 * two))) ” &&
  “ ((0 : Int) <= two) ” &&
  “ (two <= k) ” &&
  “ ((0 : Int) <= (k - two)) ” &&
  “ ((k - two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)) from hsp state hh.1
  have he : sad-2*two+2*two=sad := by omega
  have hm : MinValue k two two := by unfold MinValue; omega
  Exists blocks sorted
  rw [he]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_17 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_17
  left
  intro values n k a blocks sorted allone ones oc two sad use k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds base_sad two blocks_2) ” &&
  “ (MinValue k two use) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= n) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= n) ” &&
  “ (GreedyBlockState sorted_2 (0 : Int) (k - use) (base_sad - (2 * use)) k_2 sad) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  have hu : use ≤ two := by unfold MinValue at PreH15; omega
  have hg : GreedyBlockState sorted 0 (k-use) ((sad+2*use)-2*use) k_2 sad := by
    simpa only [show sad+2*use-2*use=sad by omega,←PreH16] using greedy_zero sorted (k-use) sad
  have hlow := safety_remaining PreH14 PreH11 hu hg
  have hbase := sadness_bounds (show 1 ≤ Zlength values by omega) PreH13.1
  Exists blocks sorted (sad+2*use)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_18 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_18
  left
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (OptimizationSafetyBounds base_sad_2 two blocks_2) ” &&
  “ (MinValue k two use) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= k) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= oc) ” &&
  “ ((0 : Int) <= (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ” &&
  “ ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) <= n) ” &&
  “ ((0 : Int) <= (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))) ” &&
  “ ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) <= n) ” &&
  “ (GreedyBlockState sorted_2 (i + 1) (k - use) (base_sad_2 - (2 * use)) (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  simp only [sub_zero] at PreH1 ⊢
  have hu : use ≤ two := by unfold MinValue at PreH17; omega
  have hp := sorted_positive PreH16 PreH13 (show 0 ≤ i ∧ i < Zlength sorted by omega)
  have hg := greedy_step PreH26 (show i < Zlength sorted by omega) PreH1
  have hlow := safety_remaining PreH16 PreH13 hu hg
  Exists blocks sorted base_sad
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_19_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_1
  left
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - sad)) ” &&
  “ ((0 : Int) <= (sad - sad)) ” &&
  “ ((sad - sad) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= sad) ” &&
  “ (sad <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  try simp only [sub_zero] at *
  have hf : FinalBudgetResult k_2 sad (sad-sad) := by unfold FinalBudgetResult; omega
  have hstop : i=Zlength sorted ∨ k_2 < Znth i sorted 0 := by omega
  have hspec := summary_result PreH16 (show 1 ≤ k ∧ k ≤ Zlength values by omega) PreH14 PreH15 PreH18 PreH27 hstop hf
  have hbase := sadness_bounds (show 1 ≤ Zlength values by omega) PreH16.1
  have hu := greedy_sad_upper PreH17 PreH14 (show 0 ≤ use by omega) PreH27
  Exists blocks sorted base_sad
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_19_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_2
  left
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - sad)) ” &&
  “ ((0 : Int) <= (sad - sad)) ” &&
  “ ((sad - sad) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= sad) ” &&
  “ (sad <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  try simp only [sub_zero] at *
  have hf : FinalBudgetResult k_2 sad (sad-sad) := by unfold FinalBudgetResult; omega
  have hstop : i=Zlength sorted ∨ k_2 < Znth i sorted 0 := by omega
  have hspec := summary_result PreH17 (show 1 ≤ k ∧ k ≤ Zlength values by omega) PreH15 PreH16 PreH19 PreH28 hstop hf
  have hbase := sadness_bounds (show 1 ≤ Zlength values by omega) PreH17.1
  have hu := greedy_sad_upper PreH18 PreH15 (show 0 ≤ use by omega) PreH28
  Exists blocks sorted base_sad
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_19_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_3
  left
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - k_2)) ” &&
  “ ((0 : Int) <= (sad - k_2)) ” &&
  “ ((sad - k_2) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= k_2) ” &&
  “ (k_2 <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  try simp only [sub_zero] at *
  have hf : FinalBudgetResult k_2 sad (sad-k_2) := by unfold FinalBudgetResult; omega
  have hstop : i=Zlength sorted ∨ k_2 < Znth i sorted 0 := by omega
  have hspec := summary_result PreH16 (show 1 ≤ k ∧ k ≤ Zlength values by omega) PreH14 PreH15 PreH18 PreH27 hstop hf
  have hbase := sadness_bounds (show 1 ≤ Zlength values by omega) PreH16.1
  have hu := greedy_sad_upper PreH17 PreH14 (show 0 ≤ use by omega) PreH27
  Exists blocks sorted base_sad
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_19_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_19_4
  left
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  change (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int), EX sorted_2 : (List Int), EX base_sad_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (((@Zlength Int) (sorted_2)) = oc) ” &&
  “ (Permutation blocks_2 sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (ExamOptimizationSummary values base_sad_2 two blocks_2) ” &&
  “ (Spec k values (sad - k_2)) ” &&
  “ ((0 : Int) <= (sad - k_2)) ” &&
  “ ((sad - k_2) < n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ ((0 : Int) <= use) ” &&
  “ (use <= n) ” &&
  “ ((-n) <= k_2) ” &&
  “ (k_2 <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  try simp only [sub_zero] at *
  have hf : FinalBudgetResult k_2 sad (sad-k_2) := by unfold FinalBudgetResult; omega
  have hstop : i=Zlength sorted ∨ k_2 < Znth i sorted 0 := by omega
  have hspec := summary_result PreH17 (show 1 ≤ k ∧ k ≤ Zlength values by omega) PreH15 PreH16 PreH19 PreH28 hstop hf
  have hbase := sadness_bounds (show 1 ≤ Zlength values by omega) PreH17.1
  have hu := greedy_sad_upper PreH18 PreH15 (show 0 ≤ use by omega) PreH28
  Exists blocks sorted base_sad
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_return_wit_2
  left
  intro values n k a i allone PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (Spec k values (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hs : Spec k values 0 := by simpa only [←PreH3,←PreH1] using full_budget_zero values
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
