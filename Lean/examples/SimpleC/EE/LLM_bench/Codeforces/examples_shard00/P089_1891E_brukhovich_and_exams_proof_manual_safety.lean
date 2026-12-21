import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_bounds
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
local instance cf00p089SafetyContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089SafetyArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089SafetyEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_safety_wit_50 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_50 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_50
  left
  intro values n k a allone sad i two run scan_savings retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
  have hb := pair_scan_bounds (show 0 ≤ i+1 by omega) PreH22
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_safety_wit_58 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_58 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_58
  left
  intro values n k a allone sad i two run scan_savings PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
  have hb := pair_scan_bounds (show 0 ≤ i+1 by omega) PreH19
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_safety_wit_61 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_61 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_61
  left
  intro values n k a allone sad i two run scan_savings PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "run" ) )) # Int |-> (run))
|--
  “ ((two + (Z.quot run 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (two + (Z.quot run 2))) ”
  have hb := pair_scan_bounds (show 0 ≤ i+1 by omega) PreH20
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_safety_wit_108 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_108 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_108
  left
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  “ ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))) ”
  simp only [sub_zero] at PreH1 ⊢
  have hp := sorted_positive PreH16 PreH13 (show 0 ≤ i ∧ i < Zlength sorted by omega)
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_safety_wit_109 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_109 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_109
  left
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg ones (0 : Int) oc sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "allone" ) )) # Int |-> (allone))
  ** ((( &( "ones" ) )) # Ptr |-> (ones))
  ** ((( &( "oc" ) )) # Int |-> (oc))
  ** ((( &( "two" ) )) # Int |-> (two))
  ** ((( &( "use" ) )) # Int |-> (use))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sad" ) )) # Int |-> (sad))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - (Znth (i - (0 : Int)) sorted (0 : Int)))))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  “ ((sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sad - ((Znth (i - (0 : Int)) sorted (0 : Int)) + 1))) ”
  simp only [sub_zero] at PreH1 ⊢
  have hp := sorted_positive PreH16 PreH13 (show 0 ≤ i ∧ i < Zlength sorted by omega)
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_safety_wit_110 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_110 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_safety_wit_110
  intro values n k a blocks sorted base_sad allone ones oc two use i sad k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 state hh
  have hp := sorted_positive PreH16 PreH13 (show 0 ≤ i ∧ i < Zlength sorted by omega)
  simp only [sub_zero] at PreH1
  have hu : Znth i sorted 0 + 1 ≤ 2147483647 := by omega
  have hl : -2147483648 ≤ Znth i sorted 0 + 1 := by omega
  simpa only [sub_zero] using And.intro hu hl

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
