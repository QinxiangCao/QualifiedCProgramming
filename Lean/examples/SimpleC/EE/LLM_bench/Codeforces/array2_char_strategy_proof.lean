import SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance array2StrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


private noncomputable abbrev proofRules : AggregateRules := naive_C_Rules

theorem array2_char_strategy1_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy1
  pre_process_default
  simp only [sizeof_char]
  pureIntros
  subst_vars
  prop_apply (proofRules.CharArray2.full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.full_split_to_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_Z) ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.full_split_to_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_Z) 0 (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_char_strategy6_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy6
  pre_process_default
  simp only [sizeof_char]
  pureIntros
  subst_vars
  have haddr : p+(i*m+j)*sizeof(CHAR) = p+i*m*sizeof(CHAR)+j*sizeof(CHAR) := by ring
  rw [haddr]
  prop_apply (proofRules.CharArray2.full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.full_split_to_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_Z) ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.full_split_to_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_Z) 0 (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_char_strategy7_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy7
  pre_process_default
  simp only [sizeof_char]
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(CHAR)*m) = p+i*m*sizeof(CHAR) := by ring
  rw [haddr]
  prop_apply (proofRules.CharArray2.full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.full_split_to_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_Z) ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.full_split_to_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_Z) 0 (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_char_strategy4_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy4
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!)

theorem array2_char_strategy5_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy5
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!)

theorem array2_char_strategy2_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy2
  pre_process_default
  simp only [sizeof_char]
  pureIntros
  subst_vars
  have hmerge := proofRules.CharArray2.missing_i_merge_to_full p i n m rows (Znth i rows __default_app1_Z) (by omega)
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_Z) ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- proofRules.CharArray2.full p n m (replace_Znth i (Znth i rows __default_app1_Z) rows) at hmerge
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hmerge ⊢
  sep_apply hmerge
  all_goals (try simp only [replace_Znth_Znth]; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_char_strategy8_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy8
  pre_process_default
  simp only [sizeof_char]
  pureIntros
  subst_vars
  have hmerge := proofRules.CharArray2.missing_i_merge_to_full p i n m rows (Znth i rows __default_app1_Z) (by omega)
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_Z) ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- proofRules.CharArray2.full p n m (replace_Znth i (Znth i rows __default_app1_Z) rows) at hmerge
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hmerge ⊢
  sep_apply hmerge
  all_goals (try simp only [replace_Znth_Znth]; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_char_strategy9_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_strategy9
  pre_process_default
  simp only [sizeof_char]
  pureIntros
  subst_vars
  have hmerge := proofRules.CharArray2.missing_i_merge_to_full p i n m rows (Znth i rows __default_app1_Z) (by omega)
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_Z) ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- proofRules.CharArray2.full p n m (replace_Znth i (Znth i rows __default_app1_Z) rows) at hmerge
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hmerge ⊢
  sep_apply hmerge
  all_goals (try simp only [replace_Znth_Znth]; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)




end SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof
