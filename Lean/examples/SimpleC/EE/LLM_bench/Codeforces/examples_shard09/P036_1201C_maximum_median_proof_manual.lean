import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_cost_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (naive_C_Rules.IntArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((need + (m - (Znth i sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (need + (m - (Znth i sorted (0 : Int))))) ”
) ∨
(
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (naive_C_Rules.IntArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((need + (m - (Znth i sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (need + (m - (Znth i sorted (0 : Int))))) ”
)

theorem proof_of_cost_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.cost_safety_wit_4 := by
  change canonical_cost_safety_wit_4
  unfold canonical_cost_safety_wit_4
  right
  intro sorted a n m i need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hv:=H9 i ⟨H10,H2⟩
  have he:=quot_half n (by omega)
  rw[half_eq] at he
  have h : need+(m-Znth i sorted 0)≤9223372036854775807 ∧ -9223372036854775808≤need+(m-Znth i sorted 0) := by omega
  exact h

private noncomputable def canonical_cost_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ” &&
  “ ((Z.quot n 2) <= (Z.quot n 2)) ” &&
  “ ((Z.quot n 2) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((Z.quot n 2) - (Z.quot n 2)) * 2000000000)) ” &&
  “ (MedianCostPrefix sorted m (Z.quot n 2) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (MedianCostPrefix sorted m (Z.quot n 2) (0 : Int)) ” &&
  “ ((Z.quot n 2) <= n) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ”
  &&  emp
)

theorem proof_of_cost_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.cost_entail_wit_1 := by
  change canonical_cost_entail_wit_1
  unfold canonical_cost_entail_wit_1
  right
  intro sorted n m H1 H2 H3 H4 H5 H6 H7 state hh
  have he:Z.quot n 2=Z.div (Zlength sorted) 2 := by rw[H5,quot_half n (by omega)]
  rw[he]
  have hb:=half_bounds sorted
  exact ⟨prefix_init sorted m,(show Z.div (Zlength sorted) 2≤n by omega),hb.1,hh.2⟩

private noncomputable def canonical_cost_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((Z.quot n 2) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (need + (m - (Znth i sorted (0 : Int))))) ” &&
  “ ((need + (m - (Znth i sorted (0 : Int)))) <= (((i + 1) - (Z.quot n 2)) * 2000000000)) ” &&
  “ (MedianCostPrefix sorted m (i + 1) (need + (m - (Znth i sorted (0 : Int))))) ”
  &&  (naive_C_Rules.IntArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  TT && emp 
|--
  “ (MedianCostPrefix sorted m (i + 1) (need + (m - (Znth i sorted (0 : Int))))) ”
  &&  emp
)

theorem proof_of_cost_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.cost_entail_wit_2 := by
  change canonical_cost_entail_wit_2
  unfold canonical_cost_entail_wit_2
  right
  intro sorted n m i need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have he:Z.quot n 2=Z.div (Zlength sorted) 2 := by rw[H7,quot_half n (by omega)]
  exact ⟨prefix_step sorted m i need (by omega) H1 H15,hh.2⟩

private noncomputable def canonical_cost_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : ( AUXLib.mono_nondec  sorted)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : ((Z.quot n 2) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH14 : (MedianCostPrefix sorted m i need)) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (naive_C_Rules.IntArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : ( AUXLib.mono_nondec  sorted)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : ((Z.quot n 2) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH14 : (MedianCostPrefix sorted m i need)) ,
  TT && emp 
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  emp
)

theorem proof_of_cost_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.cost_entail_wit_3_1 := by
  change canonical_cost_entail_wit_3_1
  unfold canonical_cost_entail_wit_3_1
  right
  intro sorted n m i need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have he:i=Zlength sorted := by omega
  rw[he] at H14
  exact ⟨H14,hh.2⟩

private noncomputable def canonical_cost_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (naive_C_Rules.IntArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  TT && emp 
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  emp
)

theorem proof_of_cost_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.cost_entail_wit_3_2 := by
  change canonical_cost_entail_wit_3_2
  unfold canonical_cost_entail_wit_3_2
  right
  intro sorted n m i need H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have he:Z.quot n 2=Z.div (Zlength sorted) 2 := by rw[H7,quot_half n (by omega)]
  exact ⟨prefix_zero_tail sorted m i need H8 (by omega) H1 H15,hh.2⟩

private noncomputable def canonical_solver_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (naive_C_Rules.IntArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (naive_C_Rules.IntArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

theorem proof_of_solver_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_safety_wit_4 := by
  change canonical_solver_safety_wit_4
  unfold canonical_solver_safety_wit_4
  right
  intro values a n k sorted lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hb:=midpoint_bounds lo hi H1
  have h : lo+Z.quot (hi-lo+1) 2≤9223372036854775807 ∧ -9223372036854775808≤lo+Z.quot (hi-lo+1) 2 := by omega
  exact h

private noncomputable def canonical_solver_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (naive_C_Rules.IntArray.full a n sorted)
  ** ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (naive_C_Rules.IntArray.full a n sorted)
  ** ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

theorem proof_of_solver_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_safety_wit_10 := by
  change canonical_solver_safety_wit_10
  unfold canonical_solver_safety_wit_10
  right
  intro values a n k sorted lo hi retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hb:=midpoint_bounds lo hi H3
  have h : lo+Z.quot (hi-lo+1) 2-1≤9223372036854775807 ∧ -9223372036854775808≤lo+Z.quot (hi-lo+1) 2-1 := by omega
  exact h

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (naive_C_Rules.IntArray.full a n l1)
|--
  EX sorted : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ” &&
  “ ((Z.quot n 2) < n) ”
  &&  (naive_C_Rules.IntArray.full a n sorted)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ ((Z.quot n 2) < n) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values n k l1 H1 H2 H3 H4 H5 H6 H7 H8 H9 state hh
  have hs:=sorted_bounds values l1 n 1 1000000000 H1 H9 H8
  have he:=quot_half n (by omega)
  rw[half_eq] at he
  exact ⟨(show Z.quot n 2<n by omega),(show 0≤Z.quot n 2 by omega),hs.2,hs.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_2 (0 : Int))) ∧ ((Znth j sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ (1 <= (Znth (Z.quot n 2) sorted (0 : Int))) ” &&
  “ ((Znth (Z.quot n 2) sorted (0 : Int)) <= 2000000000) ” &&
  “ (2000000000 <= 2000000000) ” &&
  “ (MedianSearchBounds values k (Znth (Z.quot n 2) sorted (0 : Int)) 2000000000) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  TT && emp 
|--
  “ (MedianSearchBounds values k (Znth (Z.quot n 2) sorted (0 : Int)) 2000000000) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values n k sorted H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have he:Z.quot n 2=Z.div (Zlength sorted) 2 := by rw[H7,quot_half n (by omega)]
  rw[he]
  exact ⟨search_initial values sorted k H9 H10 (by omega) ⟨by omega,H2⟩ (fun i hi=>(H8 i (by omega)).2),hh.2⟩

private noncomputable def canonical_solver_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_2 (0 : Int))) ∧ ((Znth j sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi <= 2000000000) ” &&
  “ (MedianSearchBounds values k (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  TT && emp 
|--
  “ (MedianSearchBounds values k (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_entail_wit_3_1 := by
  change canonical_solver_entail_wit_3_1
  unfold canonical_solver_entail_wit_3_1
  right
  intro values n k sorted lo hi retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hb:=midpoint_bounds lo hi H3
  have hs:=search_yes values sorted k lo hi (lo+Z.quot (hi-lo+1) 2) H12 H13 (half_inside sorted (by omega)) H17 (by omega) (by omega)
  exact ⟨hs,hb.2,(show 1≤lo+Z.quot (hi-lo+1) 2 by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_2 (0 : Int))) ∧ ((Znth j sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (MedianSearchBounds values k lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  TT && emp 
|--
  “ (MedianSearchBounds values k lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_entail_wit_3_2 := by
  change canonical_solver_entail_wit_3_2
  unfold canonical_solver_entail_wit_3_2
  right
  intro values n k sorted lo hi retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hb:=midpoint_bounds lo hi H3
  have hs:=search_no values sorted k lo hi (lo+Z.quot (hi-lo+1) 2) H12 H13 H17 (by omega)
  exact ⟨hs,(show lo+Z.quot (hi-lo+1) 2-1≤2000000000 by omega),(show lo≤lo+Z.quot (hi-lo+1) 2-1 by omega),hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  (naive_C_Rules.IntArray.full a n sorted)
|--
  EX a_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib.Spec  k values lo) ” &&
  “ (Permutation values a_after) ”
  &&  (naive_C_Rules.IntArray.full a n a_after)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib.Spec  k values lo) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values n k sorted lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  exact ⟨search_complete values k lo hi H15 H1,hh.2⟩

private noncomputable def canonical_solver_partial_solve_wit_3_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (naive_C_Rules.IntArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH5 : (hi >= (-9223372036854775808))) (PreH6 : (lo >= (-9223372036854775808))) (PreH7 : (k >= (-9223372036854775808))) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (Pre k values)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (n = ((@Zlength Int) (values)))) (PreH18 : (((@Zlength Int) (sorted)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH20 : (Permutation values sorted)) (PreH21 : ( AUXLib.mono_nondec  sorted)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 2000000000)) (PreH25 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (naive_C_Rules.IntArray.full a n sorted)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000000) ”
)

theorem proof_of_solver_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal.solver_partial_solve_wit_3_pure := by
  change canonical_solver_partial_solve_wit_3_pure
  unfold canonical_solver_partial_solve_wit_3_pure
  right
  intro values a n k sorted lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have hb:=midpoint_bounds lo hi H11
  have h : 0≤lo+Z.quot (hi-lo+1) 2 ∧ lo+Z.quot (hi-lo+1) 2≤2000000000 := by omega
  exact h

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_proof_manual
