import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_scans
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
local instance cf00p089BasicContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089BasicArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089BasicEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_gcdll_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.gcdll_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.gcdll_entail_wit_1
  left
  intro a b PreH1 PreH2 PreH3 PreH4
  change TT && emp 
|--
  EX g : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (GcdResult a b g) ” &&
  “ (GcdResult a b g) ”
  &&  emp
  have hg : GcdResult a b (Z.gcd a b) := rfl
  Exists (Z.gcd a b)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_gcdll_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.gcdll_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.gcdll_entail_wit_2
  left
  intro a b g a_2 b_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  change TT && emp 
|--
  EX g_2 : Int,
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ (GcdResult b_2 (Z.rem a_2 b_2) g_2) ” &&
  “ (GcdResult a b g_2) ”
  &&  emp
  have hr := Z.rem_bound_pos_pos a_2 b_2 (by omega) PreH1
  have hg := gcd_step PreH7 PreH5
  Exists g
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_gcdll_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.gcdll_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.gcdll_return_wit_1
  left
  intro a b g a_2 b_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  change TT && emp 
|--
  “ (GcdResult a b a_2) ”
  &&  emp
  have he : g=a_2 := gcd_exit PreH1 (by simpa only [PreH7] using PreH5)
  have hg : GcdResult a b a_2 := by simpa only [he] using PreH6
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_1
  left
  intro values n k a PreH1 PreH2 PreH3 PreH4 PreH5
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ (AllOnePrefix values (0 : Int) 1) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hp := all_one_zero values
  have hb : ∀ j, 0 ≤ j ∧ j < n → 0 ≤ Znth j values 0 ∧ Znth j values 0 ≤ 1000000000 := by simpa only [PreH5] using PreH4
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_2_1
  left
  intro values n k a i allone PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (AllOnePrefix values (i + 1) (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hp := all_one_step_miss PreH8 PreH1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_2_2
  left
  intro values n k a i allone PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= allone) ” &&
  “ (allone <= 1) ” &&
  “ (AllOnePrefix values (i + 1) allone) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hp := all_one_step_hit PreH12 PreH1
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
