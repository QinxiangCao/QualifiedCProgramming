import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_spatial
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_solver_state
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_sift_state
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_count_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_count_finish
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_heap_frame
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_proof_auto

set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SumLib CF09P063 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha


theorem proof_of_strip_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_safety_wit_4
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
  rw [quot_nonnegative _ _ (by omega)]
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_safety_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_safety_wit_10
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
  rw [quot_nonnegative _ _ (by omega)]
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_safety_wit_16 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_safety_wit_16
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
  rw [quot_nonnegative _ _ (by omega)]
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_2_1
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets)
|--
  (“ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets))
  ||
  (EX lo_2 : Int, EX hi_2 : Int,
  “ ((0 : Int) <= (lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))) ” &&
  “ ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2)) < n) ” &&
  “ (hi_2 <= INT_MAX) ” &&
  “ (lo_2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_2 >= INT_MIN) ” &&
  “ (lo_2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_2 < hi_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_2) ” &&
  “ (lo_2 <= hi_2) ” &&
  “ (hi_2 < n) ” &&
  “ ((Znth lo_2 streets (0 : Int)) <= v) ” &&
  “ (hi_2 = (n - 1)) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_2))
  ** ((( &( "hi" ) )) # Int |-> (hi_2))
  ** (naive_C_Rules.IntArray.full s n streets))
  ||
  (EX lo_3 : Int, EX hi_3 : Int,
  “ ((0 : Int) <= (lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))) ” &&
  “ ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2)) < n) ” &&
  “ (hi_3 <= INT_MAX) ” &&
  “ (lo_3 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_3 >= INT_MIN) ” &&
  “ (lo_3 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_3 < hi_3) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_3) ” &&
  “ (lo_3 <= hi_3) ” &&
  “ (hi_3 < n) ” &&
  “ ((Znth lo_3 streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi_3 + 1) streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_3))
  ** ((( &( "hi" ) )) # Int |-> (hi_3))
  ** (naive_C_Rules.IntArray.full s n streets))
  rw [quot_nonnegative _ _ (by omega)]
  apply Automation.orp_intros_left
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_2_2
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets)
|--
  (EX lo_2 : Int, EX hi_2 : Int,
  “ ((0 : Int) <= (lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))) ” &&
  “ ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2)) < n) ” &&
  “ (hi_2 <= INT_MAX) ” &&
  “ (lo_2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_2 >= INT_MIN) ” &&
  “ (lo_2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_2 < hi_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_2) ” &&
  “ (lo_2 <= hi_2) ” &&
  “ (hi_2 < n) ” &&
  “ ((Znth lo_2 streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi_2 streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_2))
  ** ((( &( "hi" ) )) # Int |-> (hi_2))
  ** (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets))
  ||
  (EX lo_3 : Int, EX hi_3 : Int,
  “ ((0 : Int) <= (lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))) ” &&
  “ ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2)) < n) ” &&
  “ (hi_3 <= INT_MAX) ” &&
  “ (lo_3 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_3 >= INT_MIN) ” &&
  “ (lo_3 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_3 < hi_3) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_3) ” &&
  “ (lo_3 <= hi_3) ” &&
  “ (hi_3 < n) ” &&
  “ ((Znth lo_3 streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi_3 + 1) streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_3))
  ** ((( &( "hi" ) )) # Int |-> (hi_3))
  ** (naive_C_Rules.IntArray.full s n streets))
  rw [quot_nonnegative _ _ (by omega)]
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_2_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_2_3
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets)
|--
  (EX lo_2 : Int, EX hi_2 : Int,
  “ ((0 : Int) <= (lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))) ” &&
  “ ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2)) < n) ” &&
  “ (hi_2 <= INT_MAX) ” &&
  “ (lo_2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_2 >= INT_MIN) ” &&
  “ (lo_2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_2 < hi_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_2) ” &&
  “ (lo_2 <= hi_2) ” &&
  “ (hi_2 < n) ” &&
  “ ((Znth lo_2 streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi_2 streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_2))
  ** ((( &( "hi" ) )) # Int |-> (hi_2))
  ** (naive_C_Rules.IntArray.full s n streets))
  ||
  (EX lo_3 : Int, EX hi_3 : Int,
  “ ((0 : Int) <= (lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))) ” &&
  “ ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2)) < n) ” &&
  “ (hi_3 <= INT_MAX) ” &&
  “ (lo_3 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_3 >= INT_MIN) ” &&
  “ (lo_3 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_3 < hi_3) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_3) ” &&
  “ (lo_3 <= hi_3) ” &&
  “ (hi_3 < n) ” &&
  “ ((Znth lo_3 streets (0 : Int)) <= v) ” &&
  “ (hi_3 = (n - 1)) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_3))
  ** ((( &( "hi" ) )) # Int |-> (hi_3))
  ** (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full s n streets))
  rw [quot_nonnegative _ _ (by omega)]
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_1
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  have hquot := quot_nonnegative ((hi-lo)+1) 2 (by omega)
  simp only [hquot] at *
  try simp only [sub_add_cancel] at *
  apply Automation.orp_intros_left
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_entail_wit_3_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_3
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  have hquot := quot_nonnegative ((hi-lo)+1) 2 (by omega)
  simp only [hquot] at *
  try simp only [sub_add_cancel] at *
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  entailer!
  all_goals omega

theorem proof_of_strip_entail_wit_3_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_4
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) + 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  have hquot := quot_nonnegative ((hi-lo)+1) 2 (by omega)
  simp only [hquot] at *
  try simp only [sub_add_cancel] at *
  apply Automation.orp_intros_right
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_entail_wit_3_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_5
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) + 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  have hquot := quot_nonnegative ((hi-lo)+1) 2 (by omega)
  simp only [hquot] at *
  try simp only [sub_add_cancel] at *
  apply Automation.orp_intros_right
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_entail_wit_3_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_entail_wit_3_6
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) + 1) streets (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full s n streets))
  have hquot := quot_nonnegative ((hi-lo)+1) 2 (by omega)
  simp only [hquot] at *
  try simp only [sub_add_cancel] at *
  apply Automation.orp_intros_right
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_strip_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_1
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full s n streets)
|--
  “ (StripIndex streets v (-1)) ”
  &&  (naive_C_Rules.IntArray.full s n streets)
  have hs : StripIndex streets v (-1) := Or.inl ⟨rfl, by
    rw [← PreH1]
    exact Znth_In_Zlength streets 0 lo ⟨by omega, by omega⟩⟩
  entailer!

theorem proof_of_strip_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_2
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full s n streets)
|--
  “ (StripIndex streets v (-1)) ”
  &&  (naive_C_Rules.IntArray.full s n streets)
  have hs : StripIndex streets v (-1) := Or.inl ⟨rfl, by
    rw [← PreH1]
    exact Znth_In_Zlength streets 0 lo ⟨by omega, by omega⟩⟩
  entailer!

theorem proof_of_strip_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_3
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full s n streets)
|--
  “ (StripIndex streets v (-1)) ”
  &&  (naive_C_Rules.IntArray.full s n streets)
  have hs : StripIndex streets v (-1) := Or.inl ⟨rfl, by
    rw [← PreH1]
    exact Znth_In_Zlength streets 0 lo ⟨by omega, by omega⟩⟩
  entailer!

theorem proof_of_strip_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_4
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full s n streets)
|--
  “ (StripIndex streets v lo) ”
  &&  (naive_C_Rules.IntArray.full s n streets)
  have hlo : lo < n - 1 := by
    by_contra h
    have he : lo = n - 1 := by omega
    rw [he, PreH8] at PreH1 PreH14
    omega
  have hs : StripIndex streets v lo := Or.inr ⟨⟨by omega, by omega⟩, by omega, by
    have he : lo = hi := by omega
    simpa only [he] using PreH15⟩
  entailer!

theorem proof_of_strip_return_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_5
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full s n streets)
|--
  “ (StripIndex streets v lo) ”
  &&  (naive_C_Rules.IntArray.full s n streets)
  have he : lo = n - 1 := by omega
  rw [he, PreH8] at PreH1 PreH14
  omega

theorem proof_of_strip_return_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.strip_return_wit_6
  left
  intro streets s n v lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full s n streets)
|--
  “ (StripIndex streets v lo) ”
  &&  (naive_C_Rules.IntArray.full s n streets)
  have he : lo = hi := by omega
  rw [he] at PreH1
  omega

theorem proof_of_item_less_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_1
  intro grp1 key1 grp2 key2 PreH1
  change TT && emp 
|--
  (“ (1 ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (grp1 ≠ grp2) ”
  &&  emp)
  ||
  (“ (1 ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (key1 ≠ key2) ”
  &&  emp)
  apply Automation.orp_intros_left
  entailer! <;> unfold ItemLe4 <;> omega

theorem proof_of_item_less_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_2
  left
  intro grp1 key1 grp2 key2 PreH1 PreH2 PreH3
  change TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ItemLe4 grp2 key2 grp1 key1) ”
  &&  emp
  entailer! <;> unfold ItemLe4 <;> omega

theorem proof_of_item_less_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_3
  left
  intro grp1 key1 grp2 key2 PreH1 PreH2 PreH3
  change TT && emp 
|--
  “ (1 ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (key1 ≠ key2) ”
  &&  emp
  entailer! <;> unfold ItemLe4 <;> omega

theorem proof_of_item_less_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.item_less_return_wit_4
  left
  intro grp1 key1 grp2 key2 PreH1 PreH2
  change TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ItemLe4 grp2 key2 grp1 key1) ”
  &&  emp
  entailer! <;> unfold ItemLe4 <;> omega

theorem proof_of_sift_items_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_1
  left
  intro groups keys n cap grp key root upper PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  change (naive_C_Rules.IntArray.full grp n groups)
  ** (naive_C_Rules.IntArray.full key n keys)
|--
  EX groups_now : (List Int), EX keys_now : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= upper) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_now)
  ** (naive_C_Rules.IntArray.full key n keys_now)
  have hp : ParallelPermutation groups keys groups keys := List.Perm.refl _
  have hb : SiftChildrenBelowParentItems groups keys root upper root := Or.inl rfl
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys)
  entailer! <;> simp only [INT_MAX] <;> omega

theorem proof_of_sift_items_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_1
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full key n keys_now)
  ** (naive_C_Rules.IntArray.full grp n groups_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper (((2 * root_2) + 1) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_now_2)
  ** (naive_C_Rules.IntArray.full key n keys_now_2)
  have hle := item_le4_zip (by omega) (by omega) (by omega) PreH3
  have hs : SelectedLargerChildItems groups_now keys_now root_2 upper (2*root_2+1+1) := by
    refine ⟨Or.inr (by omega),PreH5,?_,?_⟩
    · intro _; exact hle
    · intro _
      have he : 2*root_2+2=2*root_2+1+1 := by omega
      rw [he]
      exact item_le_refl _
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer! <;> omega

theorem proof_of_sift_items_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_2
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full key n keys_now)
  ** (naive_C_Rules.IntArray.full grp n groups_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper (((2 * root_2) + 1) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_now_2)
  ** (naive_C_Rules.IntArray.full key n keys_now_2)
  have hle := item_le4_zip (by omega) (by omega) (by omega) PreH3
  have hs : SelectedLargerChildItems groups_now keys_now root_2 upper (2*root_2+1+1) := by
    refine ⟨Or.inr (by omega),PreH5,?_,?_⟩
    · intro _; exact hle
    · intro _
      have he : 2*root_2+2=2*root_2+1+1 := by omega
      rw [he]
      exact item_le_refl _
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer! <;> omega

theorem proof_of_sift_items_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_3
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full grp n groups_now)
  ** (naive_C_Rules.IntArray.full key n keys_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_now_2)
  ** (naive_C_Rules.IntArray.full key n keys_now_2)
  have hs : SelectedLargerChildItems groups_now keys_now root_2 upper (2*root_2+1) := by
    refine ⟨Or.inl rfl,PreH2,?_,?_⟩
    · intro _; exact item_le_refl _
    · intro h; omega
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer! <;> omega

theorem proof_of_sift_items_entail_wit_4_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_4_4
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change (naive_C_Rules.IntArray.full key n keys_now)
  ** (naive_C_Rules.IntArray.full grp n groups_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_now_2)
  ** (naive_C_Rules.IntArray.full key n keys_now_2)
  have hle := item_le4_zip (by omega) (by omega) (by omega) PreH3
  have hs : SelectedLargerChildItems groups_now keys_now root_2 upper (2*root_2+1) := by
    refine ⟨Or.inl rfl,PreH5,?_,?_⟩
    · intro _; exact item_le_refl _
    · intro _
      have he : 2*root_2+2=2*root_2+1+1 := by omega
      simpa only [he] using hle
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer! <;> omega

theorem proof_of_sift_items_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_5_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_5_1
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 child retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full key n ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))
  ** (naive_C_Rules.IntArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth root_2 keys_now (0 : Int))))
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 < child) ” &&
  “ (child <= upper) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_now_2)
  ** (naive_C_Rules.IntArray.full key n keys_now_2)
  ** ((( &( "t" ) )) # Int |->_)
  have hlen : Zlength groups_now=Zlength keys_now := by omega
  have hshape := PreH16.1
  have hroot : 0≤root_2 ∧ root_2<child := by omega
  have hr : 0≤root_2 ∧ root_2<Zlength groups_now := by omega
  have hc : 0≤child ∧ child<Zlength groups_now := by omega
  have hle := item_le4_zip hlen hr hc PreH3
  have hh := sift_swap_state hlen ⟨PreH11,PreH12⟩ PreH13 (by omega) PreH16 hle PreH18 PreH19
  have hp := parallel_swap PreH17 hlen hr hc
  have hf := extraction_frame_swap hlen hroot (cut:=upper+1) (by omega) (by omega) PreH20
  have hg := swap_suffix groups_now hroot (cut:=upper+1) (hi:=n) (by omega) ⟨by omega,by omega⟩
  have hk := swap_suffix keys_now hroot (cut:=upper+1) (hi:=n) (by omega) ⟨by omega,by omega⟩
  have hgs := hg.trans PreH21
  have hks := hk.trans PreH22
  have hgl := swap_length groups_now root_2 child
  have hkl := swap_length keys_now root_2 child
  have hheap := hh.1
  have hbelow := hh.2
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (Swap groups_now root_2 child)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (Swap keys_now root_2 child)
  sep_apply (naive_C_Rules.store_int_undef_store_int ( &( "t" ) ) (Znth root_2 keys_now 0))
  entailer!
  all_goals first | omega | (simp only [Swap]; entailer!)

theorem proof_of_sift_items_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_5_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_entail_wit_5_2
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 child retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full key n ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))
  ** (naive_C_Rules.IntArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth root_2 keys_now (0 : Int))))
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 < child) ” &&
  “ (child <= upper) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_now_2)
  ** (naive_C_Rules.IntArray.full key n keys_now_2)
  ** ((( &( "t" ) )) # Int |->_)
  have hlen : Zlength groups_now=Zlength keys_now := by omega
  have hshape := PreH16.1
  have hroot : 0≤root_2 ∧ root_2<child := by omega
  have hr : 0≤root_2 ∧ root_2<Zlength groups_now := by omega
  have hc : 0≤child ∧ child<Zlength groups_now := by omega
  have hle := item_le4_zip hlen hr hc PreH3
  have hh := sift_swap_state hlen ⟨PreH11,PreH12⟩ PreH13 (by omega) PreH16 hle PreH18 PreH19
  have hp := parallel_swap PreH17 hlen hr hc
  have hf := extraction_frame_swap hlen hroot (cut:=upper+1) (by omega) (by omega) PreH20
  have hg := swap_suffix groups_now hroot (cut:=upper+1) (hi:=n) (by omega) ⟨by omega,by omega⟩
  have hk := swap_suffix keys_now hroot (cut:=upper+1) (hi:=n) (by omega) ⟨by omega,by omega⟩
  have hgs := hg.trans PreH21
  have hks := hk.trans PreH22
  have hgl := swap_length groups_now root_2 child
  have hkl := swap_length keys_now root_2 child
  have hheap := hh.1
  have hbelow := hh.2
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (Swap groups_now root_2 child)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (Swap keys_now root_2 child)
  sep_apply (naive_C_Rules.store_int_undef_store_int ( &( "t" ) ) (Znth root_2 keys_now 0))
  entailer!
  all_goals first | omega | (simp only [Swap]; entailer!)

theorem proof_of_sift_items_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_return_wit_1
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 child retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.IntArray.full key n keys_now)
  ** (naive_C_Rules.IntArray.full grp n groups_now)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = n) ” &&
  “ (((@Zlength Int) (keys_after)) = n) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (HeapParentsFromItems groups_after keys_after root upper) ” &&
  “ (ExtractionFrameItems groups_after keys_after (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_after)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_after)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_after)
  ** (naive_C_Rules.IntArray.full key n keys_after)
  have hlen : Zlength groups_now=Zlength keys_now := by omega
  have hle := item_le4_zip hlen (by omega) (by omega) PreH3
  have hh : HeapParentsFromItems groups_now keys_now root upper :=
    heap_selected_stop ⟨PreH10,PreH11⟩ PreH15.1 PreH15.2.2.1 PreH15.2.2.2 hle PreH17
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer!

theorem proof_of_sift_items_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sift_items_return_wit_2
  left
  intro groups keys n cap grp key root upper groups_now keys_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.IntArray.full grp n groups_now)
  ** (naive_C_Rules.IntArray.full key n keys_now)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = n) ” &&
  “ (((@Zlength Int) (keys_after)) = n) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (HeapParentsFromItems groups_after keys_after root upper) ” &&
  “ (ExtractionFrameItems groups_after keys_after (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_after)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_after)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (naive_C_Rules.IntArray.full grp n groups_after)
  ** (naive_C_Rules.IntArray.full key n keys_after)
  have hh : HeapParentsFromItems groups_now keys_now root upper := heap_leaf_stop PreH1 PreH14
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer!

theorem proof_of_sort_items_safety_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_safety_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_safety_wit_1
  left
  intro groups keys cap grp key cnt PreH1 PreH2 PreH3 PreH4 PreH5
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (naive_C_Rules.IntArray.full grp cnt groups)
  ** (naive_C_Rules.IntArray.full key cnt keys)
|--
  “ (((Z.quot cnt 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot cnt 2) - 1)) ”
  rw [quot_nonnegative _ _ (by omega)]
  entailer! <;> (try simp only [INT_MIN, INT_MAX]) <;> omega

theorem proof_of_sort_items_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_1
  left
  intro groups keys cap grp key cnt PreH1 PreH2 PreH3 PreH4 PreH5
  change (naive_C_Rules.IntArray.full grp cnt groups)
  ** (naive_C_Rules.IntArray.full key cnt keys)
|--
  EX groups_now : (List Int), EX keys_now : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= ((Z.quot cnt 2) - 1)) ” &&
  “ (((Z.quot cnt 2) - 1) <= ((Z.quot cnt 2) - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapParentsFromItems groups_now keys_now (((Z.quot cnt 2) - 1) + 1) (cnt - 1)) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_now)
  ** (naive_C_Rules.IntArray.full key cnt keys_now)
  rw [quot_nonnegative _ _ PreH1]
  have hp : ParallelPermutation groups keys groups keys := List.Perm.refl _
  have hh : HeapParentsFromItems groups keys (cnt/2-1+1) (cnt-1) := by
    intro child hc hp
    omega
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys)
  entailer! <;> omega

theorem proof_of_sort_items_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_2
  left
  intro groups keys cap grp key cnt groups_now keys_now root groups_after keys_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full grp cnt groups_after)
  ** (naive_C_Rules.IntArray.full key cnt keys_after)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ ((-1) <= (root - 1)) ” &&
  “ ((root - 1) <= ((Z.quot cnt 2) - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapParentsFromItems groups_now_2 keys_now_2 ((root - 1) + 1) (cnt - 1)) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_now_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_now_2)
  have hp : ParallelPermutation groups keys groups_after keys_after := PreH18.trans PreH3
  have hh : HeapParentsFromItems groups_after keys_after (root-1+1) (cnt-1) := by
    simpa only [sub_add_cancel] using PreH4
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_after)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_after)
  entailer! <;> omega

theorem proof_of_sort_items_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_3
  left
  intro groups keys cap grp key cnt groups_now keys_now root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change (naive_C_Rules.IntArray.full grp cnt groups_now)
  ** (naive_C_Rules.IntArray.full key cnt keys_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ ((-1) <= (cnt - 1)) ” &&
  “ ((cnt - 1) < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now_2 keys_now_2 (cnt - 1)) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_now_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_now_2)
  have hh : HeapParentsFromItems groups_now keys_now 0 (Zlength groups_now-1) := by
    have he : root+1=0 := by omega
    simpa only [he,PreH7] using PreH12
  have hs : HeapSortItemsState groups keys groups_now keys_now (cnt-1) := by
    simpa only [PreH7] using heap_sort_initial (by omega) (by omega) (by omega) PreH11 hh
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer! <;> omega

theorem proof_of_sort_items_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_4
  left
  intro groups keys cap grp key cnt groups_now keys_now upper PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full key cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))))
  ** (naive_C_Rules.IntArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth (0 : Int) keys_now (0 : Int))))
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ (1 <= upper) ” &&
  “ (upper <= (cnt - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 (0 : Int) (upper - 1) (0 : Int)) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 upper) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_now_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_now_2)
  ** ((( &( "t" ) )) # Int |->_)
  have hlen : Zlength groups_now=Zlength keys_now := by omega
  have hz : 0≤(0:Int) ∧ 0<Zlength groups_now := by omega
  have hu : 0≤upper ∧ upper<Zlength groups_now := by omega
  have hh : 0<upper ∧ upper<Zlength groups_now := by omega
  have hgl := swap_length groups_now 0 upper
  have hkl := swap_length keys_now 0 upper
  have hp := parallel_swap PreH11.2.2.1 hlen hz hu
  have he := heap_extract_except hlen hh PreH11.2.2.2.1
  have hf : ExtractionFrameItems (Swap groups_now 0 upper) (Swap keys_now 0 upper) upper := by
    constructor
    · simpa only [hgl,hkl] using heap_extract_suffix hlen hh PreH11
    · simpa only [hgl] using heap_extract_cross hlen hh PreH11
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (Swap groups_now 0 upper)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (Swap keys_now 0 upper)
  sep_apply (naive_C_Rules.store_int_undef_store_int ( &( "t" ) ) (Znth 0 keys_now 0))
  entailer!
  all_goals first | omega | (simp only [Swap]; entailer!)

theorem proof_of_sort_items_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_entail_wit_5
  left
  intro groups keys cap grp key cnt groups_now keys_now upper groups_after keys_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full grp cnt groups_after)
  ** (naive_C_Rules.IntArray.full key cnt keys_after)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ ((-1) <= (upper - 1)) ” &&
  “ ((upper - 1) < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now_2 keys_now_2 (upper - 1)) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_now_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_now_2)
  have hp : ParallelPermutation groups keys groups_after keys_after := PreH17.trans PreH3
  have hs : HeapSortItemsState groups keys groups_after keys_after (upper-1) := by
    refine ⟨by omega,by omega,hp,PreH4,PreH5.1,?_⟩
    intro p q hp hq
    exact PreH5.2 p q ⟨hp.1,by omega⟩ ⟨by omega,hq.2⟩
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_after)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_after)
  entailer! <;> omega

theorem proof_of_sort_items_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_return_wit_1
  left
  intro groups keys cap grp key cnt groups_now keys_now upper PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  change (naive_C_Rules.IntArray.full grp cnt groups_now)
  ** (naive_C_Rules.IntArray.full key cnt keys_now)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = cnt) ” &&
  “ (((@Zlength Int) (keys_after)) = cnt) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (ItemsIncreasing groups_after keys_after) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_after)
  ** (naive_C_Rules.IntArray.full key cnt keys_after)
  have hs := heap_sort_exit (by omega) ⟨PreH9,PreH1⟩ (by omega) PreH11
  have hp := PreH11.2.2.1
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_now)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_now)
  entailer!

theorem proof_of_sort_items_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_partial_solve_wit_1_pure
  left
  intro groups keys cap grp key cnt groups_now keys_now root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (naive_C_Rules.IntArray.full grp cnt groups_now)
  ** (naive_C_Rules.IntArray.full key cnt keys_now)
|--
  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1) + 1)) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1) root) ” &&
  “ (root <= (cnt - 1)) ” &&
  “ ((0 : Int) <= (cnt - 1)) ”
  have hquot := quot_nonnegative cnt 2 PreH2
  rw [hquot] at PreH10
  have hf : ExtractionFrameItems groups_now keys_now (cnt-1+1) := by
    simpa only [PreH7,sub_add_cancel] using extraction_frame_end (g:=groups_now) (k:=keys_now) (by omega)
  have he : HeapOrderedExceptAtFromItems groups_now keys_now root (cnt-1) root := by
    intro child hc hp hne
    exact PreH12 child hc (by omega)
  entailer! <;> omega

theorem proof_of_sort_items_partial_solve_wit_10_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_partial_solve_wit_10_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.sort_items_partial_solve_wit_10_pure
  left
  intro groups keys cap grp key cnt groups_now keys_now upper PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (naive_C_Rules.IntArray.full grp cnt groups_now)
  ** (naive_C_Rules.IntArray.full key cnt keys_now)
  ** ((( &( "t" ) )) # Int |->_)
|--
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1) + 1)) ”
  have hf : ExtractionFrameItems groups_now keys_now (upper-1+1) := by
    simpa only [sub_add_cancel] using PreH12
  entailer!

theorem proof_of_count_pairs_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_7
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
  have hprod : 0≤(j-i)*(j-i-1) := by
    by_cases he : j-i=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hb := choose_two_cap (n:=j-i) ⟨by omega,by omega⟩
  entailer! <;> omega

theorem proof_of_count_pairs_safety_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_13
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
  have hprod : 0≤(j-i)*(j-i-1) := by
    by_cases he : j-i=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hb := choose_two_cap (n:=j-i) ⟨by omega,by omega⟩
  entailer! <;> omega

theorem proof_of_count_pairs_safety_wit_25 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_25 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_25
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j p q g total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
  have hprod : 0≤(q-p)*(q-p-1) := by
    by_cases he : q-p=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hb := choose_two_cap (n:=q-p) ⟨by omega,by omega⟩
  entailer! <;> omega

theorem proof_of_count_pairs_safety_wit_31 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_31 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_safety_wit_31
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j p q g total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
  have hprod : 0≤(q-p)*(q-p-1) := by
    by_cases he : q-p=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hb := choose_two_cap (n:=q-p) ⟨by omega,by omega⟩
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_1
  left
  intro groups keys cap grp key cnt groups_after keys_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  change (naive_C_Rules.IntArray.full grp cnt groups_after)
  ** (naive_C_Rules.IntArray.full key cnt keys_after)
|--
  EX groups_sorted : (List Int), EX keys_sorted : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted)) = cnt) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted keys_sorted) ” &&
  “ (ItemsIncreasing groups_sorted keys_sorted) ” &&
  “ (PairCountPrefix groups_sorted keys_sorted (0 : Int) (0 : Int)) ” &&
  “ (ValueRunBoundary groups_sorted (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
  have hc : PairCountPrefix groups_after keys_after 0 0 := (pair_card_empty 0 0 _ (le_refl _)).symm
  have hb : ValueRunBoundary groups_after 0 := Or.inl rfl
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_after)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_after)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_2
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < cnt) ” &&
  “ (i <= i) ” &&
  “ (i <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 i total) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (SameValueRange groups_sorted_2 i i) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2)
  have hs : SameValueRange groups_sorted i i := by intro q hq; omega
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_3
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < cnt) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 i total) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (SameValueRange groups_sorted_2 i (j + 1)) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2)
  have hs := same_value_extend PreH18 PreH1
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_4_1
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= i) ” &&
  “ (i <= j) ” &&
  “ ((j - i) = (j - i)) ” &&
  “ ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ” &&
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j i) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2)
  have hij : i<j := by omega
  have hb : ValueRunBoundary groups_sorted j := Or.inr (Or.inl (by omega))
  have hprod : 0≤(j-i)*(j-i-1) := by
    by_cases he : j-i=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hc := count_group_initial (j:=j) PreH15
  have hl := choose_two_nonnegative (n:=j-i) (by omega)
  have hu := pair_count_plus_run_cap ⟨by omega,by omega⟩ (by omega) PreH15
  have hr : RangeRunBoundary keys_sorted i j i := Or.inl rfl
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_4_2
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= i) ” &&
  “ (i <= j) ” &&
  “ ((j - i) = (j - i)) ” &&
  “ ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ” &&
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j i) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2)
  have hij : i<j := by
    by_contra h
    have he : j=i := by omega
    exact PreH1 (congrArg (fun t => Znth t groups_sorted 0) he)
  have hb : ValueRunBoundary groups_sorted j := Or.inr (Or.inr ⟨⟨by omega,by omega⟩,by
    have he := PreH18 (j-1) ⟨by omega,by omega⟩
    omega⟩)
  have hprod : 0≤(j-i)*(j-i-1) := by
    by_cases he : j-i=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hc := count_group_initial (j:=j) PreH16
  have hl := choose_two_nonnegative (n:=j-i) (by omega)
  have hu := pair_count_plus_run_cap ⟨by omega,by omega⟩ (by omega) PreH16
  have hr : RangeRunBoundary keys_sorted i j i := Or.inl rfl
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_5
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j p g total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "q" ) )) # Int |-> (p))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_2 : Int, EX j_2 : Int, EX p_2 : Int, EX q : Int, EX g_2 : Int, EX total_2 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < j_2) ” &&
  “ (j_2 <= cnt) ” &&
  “ (i_2 <= p_2) ” &&
  “ (p_2 < j_2) ” &&
  “ (p_2 <= q) ” &&
  “ (q <= j_2) ” &&
  “ ((0 : Int) <= p_2) ” &&
  “ (p_2 < cnt) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= cnt) ” &&
  “ (q = j_2) ” &&
  “ (g_2 = (j_2 - i_2)) ” &&
  “ ((0 : Int) <= total_2) ” &&
  “ (total_2 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_2) ” &&
  “ (SameValueRange groups_sorted_2 i_2 j_2) ” &&
  “ (SameValueRange keys_sorted_2 p_2 q) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_2 j_2 p_2) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_2 j_2 p_2 total_2) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "p" ) )) # Int |-> (p_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g_2))
  ** ((( &( "total" ) )) # Int64 |-> (total_2))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2))
  ||
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_3 : Int, EX j_3 : Int, EX p_3 : Int, EX q_2 : Int, EX g_3 : Int, EX total_3 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 < j_3) ” &&
  “ (j_3 <= cnt) ” &&
  “ (i_3 <= p_3) ” &&
  “ (p_3 < j_3) ” &&
  “ (p_3 <= q_2) ” &&
  “ (q_2 <= j_3) ” &&
  “ ((0 : Int) <= p_3) ” &&
  “ (p_3 < cnt) ” &&
  “ ((0 : Int) <= q_2) ” &&
  “ (q_2 <= cnt) ” &&
  “ (q_2 < j_3) ” &&
  “ (q_2 < cnt) ” &&
  “ (g_3 = (j_3 - i_3)) ” &&
  “ ((0 : Int) <= total_3) ” &&
  “ (total_3 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_3) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_3) ” &&
  “ (SameValueRange groups_sorted_2 i_3 j_3) ” &&
  “ (SameValueRange keys_sorted_2 p_3 q_2) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_3 j_3 p_3) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_3 j_3 p_3 total_3) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_3))
  ** ((( &( "j" ) )) # Int |-> (j_3))
  ** ((( &( "p" ) )) # Int |-> (p_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "g" ) )) # Int64 |-> (g_3))
  ** ((( &( "total" ) )) # Int64 |-> (total_3))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2))
  have hs : SameValueRange keys_sorted p p := by intro q hq; omega
  apply Automation.orp_intros_right
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (i)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (j)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (p)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (p)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (g)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (total)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_6
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j p q g total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> ((q + 1)))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted)
|--
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_2 : Int, EX j_2 : Int, EX p_2 : Int, EX q_2 : Int, EX g_2 : Int, EX total_2 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < j_2) ” &&
  “ (j_2 <= cnt) ” &&
  “ (i_2 <= p_2) ” &&
  “ (p_2 < j_2) ” &&
  “ (p_2 <= q_2) ” &&
  “ (q_2 <= j_2) ” &&
  “ ((0 : Int) <= p_2) ” &&
  “ (p_2 < cnt) ” &&
  “ ((0 : Int) <= q_2) ” &&
  “ (q_2 <= cnt) ” &&
  “ (q_2 = j_2) ” &&
  “ (g_2 = (j_2 - i_2)) ” &&
  “ ((0 : Int) <= total_2) ” &&
  “ (total_2 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_2) ” &&
  “ (SameValueRange groups_sorted_2 i_2 j_2) ” &&
  “ (SameValueRange keys_sorted_2 p_2 q_2) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_2 j_2 p_2) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_2 j_2 p_2 total_2) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "p" ) )) # Int |-> (p_2))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "g" ) )) # Int64 |-> (g_2))
  ** ((( &( "total" ) )) # Int64 |-> (total_2))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2))
  ||
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_3 : Int, EX j_3 : Int, EX p_3 : Int, EX q_3 : Int, EX g_3 : Int, EX total_3 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 < j_3) ” &&
  “ (j_3 <= cnt) ” &&
  “ (i_3 <= p_3) ” &&
  “ (p_3 < j_3) ” &&
  “ (p_3 <= q_3) ” &&
  “ (q_3 <= j_3) ” &&
  “ ((0 : Int) <= p_3) ” &&
  “ (p_3 < cnt) ” &&
  “ ((0 : Int) <= q_3) ” &&
  “ (q_3 <= cnt) ” &&
  “ (q_3 < j_3) ” &&
  “ (q_3 < cnt) ” &&
  “ (g_3 = (j_3 - i_3)) ” &&
  “ ((0 : Int) <= total_3) ” &&
  “ (total_3 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_3) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_3) ” &&
  “ (SameValueRange groups_sorted_2 i_3 j_3) ” &&
  “ (SameValueRange keys_sorted_2 p_3 q_3) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_3 j_3 p_3) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_3 j_3 p_3 total_3) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_3))
  ** ((( &( "j" ) )) # Int |-> (j_3))
  ** ((( &( "p" ) )) # Int |-> (p_3))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "g" ) )) # Int64 |-> (g_3))
  ** ((( &( "total" ) )) # Int64 |-> (total_3))
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2))
  have hs := same_value_extend PreH29 PreH1
  by_cases he : q+1=j
  · apply Automation.orp_intros_left
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (i)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (j)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (p)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (q+1)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (g)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (total)
    entailer! <;> omega
  · apply Automation.orp_intros_right
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (i)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (j)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (p)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (q+1)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (g)
    apply Automation.exp_right_rule (CRules := naive_C_Rules) (total)
    entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_7_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_7_1
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j p q g total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= q) ” &&
  “ (q <= j) ” &&
  “ (g = (j - i)) ” &&
  “ ((0 : Int) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ” &&
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j q) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j q (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2)
  have hb : RangeRunBoundary keys_sorted i j q := Or.inr (Or.inl PreH18)
  have hprod : 0≤(q-p)*(q-p-1) := by
    by_cases he : q-p=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hc := count_group_advance ⟨by omega,by omega⟩ (by omega) ⟨by omega,by omega,by omega⟩
    PreH23 PreH26 PreH28 PreH27 PreH29
  have hl := count_group_nonnegative ⟨by omega,by omega⟩ hc
  have hu := count_group_upper ⟨by omega,by omega⟩ (by omega) hc
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_7_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_7_2
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j p q g total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  change (naive_C_Rules.IntArray.full key cnt keys_sorted)
  ** (naive_C_Rules.IntArray.full grp cnt groups_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= q) ” &&
  “ (q <= j) ” &&
  “ (g = (j - i)) ” &&
  “ ((0 : Int) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ” &&
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j q) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j q (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2)
  have hpq : p<q := by
    by_contra h
    have he : q=p := by omega
    exact PreH1 (congrArg (fun t => Znth t keys_sorted 0) he)
  have hb : RangeRunBoundary keys_sorted i j q := Or.inr (Or.inr ⟨⟨by omega,by omega⟩,by
    have he := PreH29 (q-1) ⟨by omega,by omega⟩
    omega⟩)
  have hprod : 0≤(q-p)*(q-p-1) := by
    by_cases he : q-p=0
    · rw [he]; omega
    · exact mul_nonneg (by omega) (by omega)
  rw [quot_nonnegative _ _ hprod]
  have hc := count_group_advance ⟨by omega,by omega⟩ (by omega) ⟨by omega,by omega,by omega⟩
    PreH25 PreH28 PreH30 PreH29 PreH31
  have hl := count_group_nonnegative ⟨by omega,by omega⟩ hc
  have hu := count_group_upper ⟨by omega,by omega⟩ (by omega) hc
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer! <;> omega

theorem proof_of_count_pairs_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_entail_wit_8
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i j p g total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 j total) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_sorted_2)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted_2)
  have he : p=j := by omega
  have hc : CountGroupPhase groups_sorted keys_sorted i j j total := by simpa only [he] using PreH21
  have hf := count_group_complete ⟨PreH7,PreH8⟩ (by omega) PreH16 PreH17 PreH19 hc
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer! <;> omega

theorem proof_of_count_pairs_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.count_pairs_return_wit_1
  left
  intro groups keys cap grp key cnt groups_sorted keys_sorted i total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full grp cnt groups_sorted)
  ** (naive_C_Rules.IntArray.full key cnt keys_sorted)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = cnt) ” &&
  “ (((@Zlength Int) (keys_after)) = cnt) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (PairCountPrefix groups keys cnt total) ”
  &&  (naive_C_Rules.IntArray.full grp cnt groups_after)
  ** (naive_C_Rules.IntArray.full key cnt keys_after)
  have he : i=cnt := by omega
  have hc : PairCountPrefix groups_sorted keys_sorted cnt total := by simpa only [he] using PreH13
  have hf := pair_count_parallel PreH5 PreH6 PreH11 hc
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (groups_sorted)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (keys_sorted)
  entailer!

theorem proof_of_solver_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_safety_wit_16 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_safety_wit_16
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail nv nh retval groups_after keys_after retval_2 groups_after_2 keys_after_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ha_grp nh groups_after_2)
  ** (naive_C_Rules.IntArray.full ha_key nh keys_after_2)
  ** (naive_C_Rules.IntArray.full va_grp nv groups_after)
  ** (naive_C_Rules.IntArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  “ ((retval + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval + retval_2)) ”
  have hvn := Zlength_nonneg vg
  have hhn := Zlength_nonneg hg
  have hvt := Zlength_nonneg vg_tail
  have hht := Zlength_nonneg hg_tail
  have hv := pair_count_bounds (by omega) PreH8
  have hh := pair_count_bounds (by omega) PreH4
  have hvc := choose_two_cap (n:=nv) ⟨by omega,by omega⟩
  have hhc := choose_two_cap (n:=nh) ⟨by omega,by omega⟩
  entailer! <;> omega

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_1
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full_shape va_grp k)
  ** (naive_C_Rules.IntArray.full_shape va_key k)
  ** (naive_C_Rules.IntArray.full_shape ha_grp k)
  ** (naive_C_Rules.IntArray.full_shape ha_key k)
|--
  EX vg : (List Int), EX vk : (List Int), EX hg : (List Int), EX hk : (List Int), EX vg_tail : (List Int), EX vk_tail : (List Int), EX hg_tail : (List Int), EX hk_tail : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((@Zlength Int) (vg)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (vk)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (hg)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (hk)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - (0 : Int))) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (0 : Int) vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (0 : Int) vg vk hg hk) ”
  &&  (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp (0 : Int) vg)
  ** (naive_C_Rules.IntArray.seg va_grp (0 : Int) k vg_tail)
  ** (naive_C_Rules.IntArray.full va_key (0 : Int) vk)
  ** (naive_C_Rules.IntArray.seg va_key (0 : Int) k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp (0 : Int) hg)
  ** (naive_C_Rules.IntArray.seg ha_grp (0 : Int) k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key (0 : Int) hk)
  ** (naive_C_Rules.IntArray.seg ha_key (0 : Int) k hk_tail)
  have hx : StreetCoordinateBounds x_lines := by intro i hi; exact PreH7 i ⟨hi.1,by omega⟩
  have hy : StreetCoordinateBounds y_lines := by intro i hi; exact PreH8 i ⟨hi.1,by omega⟩
  have hp : PeopleCoordinateBounds people := by
    intro i hi
    have hb := PreH9 i ⟨hi.1,by omega⟩
    rw [Znth_indep people i __default (0,0) hi] at hb
    exact ⟨hb.1.1,⟨hb.1.2,hb.2⟩⟩
  have hc := classified_nil x_lines y_lines people
  have hcc := classified_counts_nil x_lines y_lines people
  sep_apply (naive_C_Rules.IntArray.full_shape_to_seg_shape va_grp k)
  sep_apply (shape_has_values va_grp 0 k (by omega))
  Intros vg_tail
  prop_apply (naive_C_Rules.IntArray.seg_Zlength va_grp 0 k vg_tail)
  pureIntros
  sep_apply (naive_C_Rules.IntArray.full_shape_to_seg_shape va_key k)
  sep_apply (shape_has_values va_key 0 k (by omega))
  Intros vk_tail
  prop_apply (naive_C_Rules.IntArray.seg_Zlength va_key 0 k vk_tail)
  pureIntros
  sep_apply (naive_C_Rules.IntArray.full_shape_to_seg_shape ha_grp k)
  sep_apply (shape_has_values ha_grp 0 k (by omega))
  Intros hg_tail
  prop_apply (naive_C_Rules.IntArray.seg_Zlength ha_grp 0 k hg_tail)
  pureIntros
  sep_apply (naive_C_Rules.IntArray.full_shape_to_seg_shape ha_key k)
  sep_apply (shape_has_values ha_key 0 k (by omega))
  Intros hk_tail
  prop_apply (naive_C_Rules.IntArray.seg_Zlength ha_key 0 k hk_tail)
  pureIntros
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([]:List Int)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([]:List Int)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([]:List Int)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([]:List Int)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk_tail)
  entailer!
  sep_apply_right ((naive_C_Rules.IntArray.full_empty va_grp 0).2)
  sep_apply_right ((naive_C_Rules.IntArray.full_empty va_key 0).2)
  sep_apply_right ((naive_C_Rules.IntArray.full_empty ha_grp 0).2)
  sep_apply_right ((naive_C_Rules.IntArray.full_empty ha_key 0).2)
  entailer!


theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_2_1
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail p nv nh retval retval_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  change (naive_C_Rules.IntArray.seg va_key nv k ((@replace_Znth Int) ((nv - nv)) ((Znth p person_x (0 : Int))) (vk_tail)))
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp nv vg)
  ** (naive_C_Rules.IntArray.full va_key nv vk)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_next : (List Int), EX vk_next : (List Int), EX hg_next : (List Int), EX hk_next : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= (nv + 1)) ” &&
  “ ((nv + 1) <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_next)) = (nv + 1)) ” &&
  “ (((@Zlength Int) (vk_next)) = (nv + 1)) ” &&
  “ (((@Zlength Int) (hg_next)) = nh) ” &&
  “ (((@Zlength Int) (hk_next)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - (nv + 1))) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - (nv + 1))) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (vg_next = (vg_2 ++ (retval :: (@List.nil Int)))) ” &&
  “ (vk_next = (vk_2 ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (hg_next = hg_2) ” &&
  “ (hk_next = hk_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ”
  &&  (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp (nv + 1) vg_next)
  ** (naive_C_Rules.IntArray.seg va_grp (nv + 1) k vg_tail_2)
  ** (naive_C_Rules.IntArray.full va_key (nv + 1) vk_next)
  ** (naive_C_Rules.IntArray.seg va_key (nv + 1) k vk_tail_2)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg_next)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail_2)
  ** (naive_C_Rules.IntArray.full ha_key nh hk_next)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail_2)
  have hp : 0≤p ∧ p<Zlength people := by omega
  have hm := PreH20 p ⟨by omega,by omega⟩
  rw [Znth_indep people p __default (0,0) hp] at hm
  have hs : StripIndex y_lines (Znth p people (0,0)).2 retval := by rw [←hm.2]; exact PreH3
  have hc := classify_vertical PreH16 hp hs PreH1 hm.1 PreH35 PreH36
  have hcl := hc.1
  have hcc := hc.2
  have hvg := tail_length (by omega) PreH31
  have hvk := tail_length (by omega) PreH32
  have hvglen : Zlength (vg++[retval])=nv+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  have hvklen : Zlength (vk++[Znth p person_x 0])=nv+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  simp only [Int.sub_self]
  sep_apply (append_stored_prefix va_grp nv k retval vg vg_tail ⟨by omega,by omega⟩ PreH31)
  sep_apply (append_stored_prefix va_key nv k (Znth p person_x 0) vk vk_tail ⟨by omega,by omega⟩ PreH32)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg++[retval])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk++[Znth p person_x 0])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg_tail.tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk_tail.tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk_tail)
  entailer! <;> omega

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_2_2
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail p nv nh retval retval_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37
  change (naive_C_Rules.IntArray.seg ha_key nh k ((@replace_Znth Int) ((nh - nh)) ((Znth p person_y (0 : Int))) (hk_tail)))
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full va_grp nv vg)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.full va_key nv vk)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_next : (List Int), EX vk_next : (List Int), EX hg_next : (List Int), EX hk_next : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= (nh + 1)) ” &&
  “ ((nh + 1) <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_next)) = nv) ” &&
  “ (((@Zlength Int) (vk_next)) = nv) ” &&
  “ (((@Zlength Int) (hg_next)) = (nh + 1)) ” &&
  “ (((@Zlength Int) (hk_next)) = (nh + 1)) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - (nh + 1))) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - (nh + 1))) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (retval < (0 : Int)) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (vg_next = vg_2) ” &&
  “ (vk_next = vk_2) ” &&
  “ (hg_next = (hg_2 ++ (retval_2 :: (@List.nil Int)))) ” &&
  “ (hk_next = (hk_2 ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ”
  &&  (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp nv vg_next)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail_2)
  ** (naive_C_Rules.IntArray.full va_key nv vk_next)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail_2)
  ** (naive_C_Rules.IntArray.full ha_grp (nh + 1) hg_next)
  ** (naive_C_Rules.IntArray.seg ha_grp (nh + 1) k hg_tail_2)
  ** (naive_C_Rules.IntArray.full ha_key (nh + 1) hk_next)
  ** (naive_C_Rules.IntArray.seg ha_key (nh + 1) k hk_tail_2)
  have hp : 0≤p ∧ p<Zlength people := by omega
  have hm := PreH21 p ⟨by omega,by omega⟩
  rw [Znth_indep people p __default (0,0) hp] at hm
  have hneg := strip_negative PreH4 PreH2
  have hys : StripIndex y_lines (Znth p people (0,0)).2 (-1) := by rw [←hm.2,←hneg.1]; exact PreH4
  have hxs : StripIndex x_lines (Znth p people (0,0)).1 retval_2 := by rw [←hm.1]; exact PreH3
  have hc := classify_horizontal PreH17 hp hys hxs PreH1 hm.2 PreH36 PreH37
  have hcl := hc.1
  have hcc := hc.2
  have hhg := tail_length (by omega) PreH34
  have hhk := tail_length (by omega) PreH35
  have hhglen : Zlength (hg++[retval_2])=nh+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  have hhklen : Zlength (hk++[Znth p person_y 0])=nh+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  simp only [Int.sub_self]
  sep_apply (append_stored_prefix ha_grp nh k retval_2 hg hg_tail ⟨by omega,by omega⟩ PreH34)
  sep_apply (append_stored_prefix ha_key nh k (Znth p person_y 0) hk hk_tail ⟨by omega,by omega⟩ PreH35)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg++[retval_2])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk++[Znth p person_y 0])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg_tail.tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk_tail.tail)
  entailer! <;> omega

theorem proof_of_solver_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_2_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_2_3
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail p nv nh retval retval_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37
  change (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp nv vg)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.full va_key nv vk)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_next : (List Int), EX vk_next : (List Int), EX hg_next : (List Int), EX hk_next : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_next)) = nv) ” &&
  “ (((@Zlength Int) (vk_next)) = nv) ” &&
  “ (((@Zlength Int) (hg_next)) = nh) ” &&
  “ (((@Zlength Int) (hk_next)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (retval < (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (vg_next = vg_2) ” &&
  “ (vk_next = vk_2) ” &&
  “ (hg_next = hg_2) ” &&
  “ (hk_next = hk_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ”
  &&  (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp nv vg_next)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail_2)
  ** (naive_C_Rules.IntArray.full va_key nv vk_next)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail_2)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg_next)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail_2)
  ** (naive_C_Rules.IntArray.full ha_key nh hk_next)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail_2)
  have hp : 0≤p ∧ p<Zlength people := by omega
  have hm := PreH21 p ⟨by omega,by omega⟩
  rw [Znth_indep people p __default (0,0) hp] at hm
  have hneg := strip_negative PreH4 PreH2
  have hys : StripIndex y_lines (Znth p people (0,0)).2 (-1) := by rw [←hm.2,←hneg.1]; exact PreH4
  have hnegx := strip_negative PreH3 PreH1
  have hxs : StripIndex x_lines (Znth p people (0,0)).1 (-1) := by rw [←hm.1,←hnegx.1]; exact PreH3
  have hc := classify_intersection PreH17 hp hys hxs PreH36 PreH37
  have hcl := hc.1
  have hcc := hc.2
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk_tail)
  entailer! <;> omega

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_entail_wit_4
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail p nv nh __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  change (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp nv vg)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.full va_key nv vk)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ (((@Zlength Int) (vg_2)) = nv) ” &&
  “ (((@Zlength Int) (vk_2)) = nv) ” &&
  “ (((@Zlength Int) (hg_2)) = nh) ” &&
  “ (((@Zlength Int) (hk_2)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people k vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people k vg_2 vk_2 hg_2 hk_2) ”
  &&  (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp nv vg_2)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail_2)
  ** (naive_C_Rules.IntArray.full va_key nv vk_2)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail_2)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg_2)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail_2)
  ** (naive_C_Rules.IntArray.full ha_key nh hk_2)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail_2)
  have he : p=k := by omega
  have hc : ClassifiedPrefix x_lines y_lines people k vg vk hg hk := by simpa only [he] using PreH32
  have hcc : ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk := by simpa only [he] using PreH33
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (vk_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hg_tail)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (hk_tail)
  entailer!

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_return_wit_1
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail nv nh retval groups_after keys_after retval_2 groups_after_2 keys_after_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  change (naive_C_Rules.IntArray.full ha_grp nh groups_after_2)
  ** (naive_C_Rules.IntArray.full ha_key nh keys_after_2)
  ** (naive_C_Rules.IntArray.full va_grp nv groups_after)
  ** (naive_C_Rules.IntArray.full va_key nv keys_after)
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  “ (Spec x_lines y_lines people (retval + retval_2)) ”
  &&  (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full_shape va_grp k)
  ** (naive_C_Rules.IntArray.full_shape va_key k)
  ** (naive_C_Rules.IntArray.full_shape ha_grp k)
  ** (naive_C_Rules.IntArray.full_shape ha_key k)
  have hc : ClassifiedCountsCorrect x_lines y_lines people (Zlength people) vg vk hg hk := by
    simpa only [PreH17] using PreH34
  have hv : PairCountPrefix vg vk (Zlength vg) retval := by simpa only [PreH25] using PreH8
  have hh : PairCountPrefix hg hk (Zlength hg) retval_2 := by simpa only [PreH27] using PreH4
  have hs := classified_full_spec hc hv hh
  have hvn := Zlength_nonneg vg
  have hhn := Zlength_nonneg hg
  have hvt := Zlength_nonneg vg_tail
  have hht := Zlength_nonneg hg_tail
  sep_apply (discard_split_shape va_grp nv k groups_after vg_tail ⟨by omega,by omega⟩)
  sep_apply (discard_split_shape va_key nv k keys_after vk_tail ⟨by omega,by omega⟩)
  sep_apply (discard_split_shape ha_grp nh k groups_after_2 hg_tail ⟨by omega,by omega⟩)
  sep_apply (discard_split_shape ha_key nh k keys_after_2 hk_tail ⟨by omega,by omega⟩)
  entailer!

theorem proof_of_solver_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_2_pure
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail p nv nh __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full va_grp nv vg)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.full va_key nv vk)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth p person_y (0 : Int)) <= 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_y (0 : Int))) ” &&
  “ ((Znth (m - 1) y_lines (0 : Int)) = 1000000) ” &&
  “ ((Znth (0 : Int) y_lines (0 : Int)) = (0 : Int)) ” &&
  “ ( AUXLib.mono_inc  y_lines) ”
  have hp : 0≤p ∧ p<Zlength people := by omega
  have hb := PreH16 p hp
  have hm := PreH17 p ⟨by omega,by omega⟩
  rw [Znth_indep people p __default (0,0) hp] at hm
  have hmono := PreH13.2.2.1
  have hfirst := PreH13.2.2.2.2.2.1
  have hlast : Znth (m-1) y_lines 0=1000000 := by simpa only [PreH9] using PreH13.2.2.2.2.2.2.1
  entailer! <;> omega

theorem proof_of_solver_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_4_pure
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail p nv nh retval __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full va_grp nv vg)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.full va_key nv vk)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth p person_x (0 : Int)) <= 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_x (0 : Int))) ” &&
  “ ((Znth (n - 1) x_lines (0 : Int)) = 1000000) ” &&
  “ ((Znth (0 : Int) x_lines (0 : Int)) = (0 : Int)) ” &&
  “ ( AUXLib.mono_inc  x_lines) ”
  have hp : 0≤p ∧ p<Zlength people := by omega
  have hb := PreH17 p hp
  have hm := PreH18 p ⟨by omega,by omega⟩
  rw [Znth_indep people p __default (0,0) hp] at hm
  have hmono := PreH14.2.1
  have hfirst := PreH14.2.2.2.1
  have hlast : Znth (n-1) x_lines 0=1000000 := by simpa only [PreH9] using PreH14.2.2.2.2.1
  entailer! <;> omega

theorem proof_of_solver_partial_solve_wit_11_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_11_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_11_pure
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail nv nh __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.full va_grp nv vg)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.full va_key nv vk)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  “ (nv <= k) ” &&
  “ ((0 : Int) <= nv) ”
  have hl := Zlength_nonneg vg
  have ht := Zlength_nonneg vg_tail
  entailer! <;> omega

theorem proof_of_solver_partial_solve_wit_12_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_12_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal.solver_partial_solve_wit_12_pure
  left
  intro x_lines y_lines people person_x person_y xs n ys m px py k va_grp va_key ha_grp ha_key vg vk hg hk vg_tail vk_tail hg_tail hk_tail nv nh retval groups_after keys_after __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full va_grp nv groups_after)
  ** (naive_C_Rules.IntArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (naive_C_Rules.IntArray.full xs n x_lines)
  ** (naive_C_Rules.IntArray.full ys m y_lines)
  ** (naive_C_Rules.IntArray.full px k person_x)
  ** (naive_C_Rules.IntArray.full py k person_y)
  ** (naive_C_Rules.IntArray.seg va_grp nv k vg_tail)
  ** (naive_C_Rules.IntArray.seg va_key nv k vk_tail)
  ** (naive_C_Rules.IntArray.full ha_grp nh hg)
  ** (naive_C_Rules.IntArray.seg ha_grp nh k hg_tail)
  ** (naive_C_Rules.IntArray.full ha_key nh hk)
  ** (naive_C_Rules.IntArray.seg ha_key nh k hk_tail)
|--
  “ (nh <= k) ” &&
  “ ((0 : Int) <= nh) ”
  have hl := Zlength_nonneg hg
  have ht := Zlength_nonneg hg_tail
  entailer! <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_proof_manual
