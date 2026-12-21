import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem abs_bridge (x:Int):Z.abs x=|x| := by
  by_cases hx:0  ≤  x
  · rw[abs_of_nonneg hx];exact (Z.abs_eq_iff x).mpr hx
  · rw[abs_of_neg (by omega)]
    have hh:=(Z.abs_eq_iff (-x)).mpr (by omega)
    rw[Z.abs_neg] at hh
    exact hh

private noncomputable def canonical_iabs_return_wit_1 : Prop :=
(
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
)

theorem proof_of_iabs_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.iabs_return_wit_1 := by
  change canonical_iabs_return_wit_1
  unfold canonical_iabs_return_wit_1
  right
  intro x H1 H2 H3
  have he:Z.abs x = -x := by rw[abs_bridge];exact abs_of_neg H1
  intro state hh
  exact ⟨he.symm,hh.2⟩

private noncomputable def canonical_iabs_return_wit_2 : Prop :=
(
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
)

theorem proof_of_iabs_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.iabs_return_wit_2 := by
  change canonical_iabs_return_wit_2
  unfold canonical_iabs_return_wit_2
  right
  intro x H1 H2 H3
  have he:Z.abs x = x := by rw[abs_bridge];exact abs_of_nonneg H1
  intro state hh
  exact ⟨he.symm,hh.2⟩

private noncomputable def canonical_solver_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (naive_C_Rules.IntArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((odd + retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (odd + retval)) ”
) ∨
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (naive_C_Rules.IntArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((odd + retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (odd + retval)) ”
)

theorem proof_of_solver_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.solver_safety_wit_4 := by
  change canonical_solver_safety_wit_4
  unfold canonical_solver_safety_wit_4
  right
  intro positions p half sorted i odd even retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hb:=distance_bounds (Znth i sorted 0) i half ⟨H11,H2⟩ (H8 i ⟨H11,H2⟩) H4
  rw[abs_bridge] at H1
  change retval=|Znth i sorted 0-(2*i+1)| at H1
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (naive_C_Rules.IntArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((even + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (even + retval_2)) ”
) ∨
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (naive_C_Rules.IntArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((even + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (even + retval_2)) ”
)

theorem proof_of_solver_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.solver_safety_wit_10 := by
  change canonical_solver_safety_wit_10
  unfold canonical_solver_safety_wit_10
  right
  intro positions p half sorted i odd even retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hb:=distance_bounds (Znth i sorted 0) i half ⟨H12,H3⟩ (H9 i ⟨H12,H3⟩) H5
  rw[abs_bridge] at H1
  change retval_2=|Znth i sorted 0-(2*i+2)| at H1
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (positions : (List Int)) (p : Int) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  (naive_C_Rules.IntArray.full p half l1)
|--
  EX sorted : (List Int),
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= half) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100 * (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100 * (0 : Int))) ” &&
  “ (ChessCostPrefix sorted (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full p half sorted)
) ∨
(
forall (positions : (List Int)) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  TT && emp 
|--
  “ (ChessCostPrefix l1 (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) <= (2 * half)))) ” &&
  “ (((@Zlength Int) (l1)) = half) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro positions half l1 H1 H2 H3 H4 H5 H6 H7
  have hl:Zlength l1=half:=by rw[perm_length H1];exact H7.symm
  have hb:=perm_bounds H1 half 1 (2*half) H7.symm H6
  intro state hh
  exact ⟨prefix_zero l1,hb,hl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (naive_C_Rules.IntArray.full p half sorted)
|--
  EX sorted_2 : (List Int),
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted_2)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= half) ” &&
  “ ((0 : Int) <= (odd + retval)) ” &&
  “ ((odd + retval) <= (100 * (i + 1))) ” &&
  “ ((0 : Int) <= (even + retval_2)) ” &&
  “ ((even + retval_2) <= (100 * (i + 1))) ” &&
  “ (ChessCostPrefix sorted_2 (i + 1) (odd + retval) (even + retval_2)) ”
  &&  (naive_C_Rules.IntArray.full p half sorted_2)
) ∨
(
forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  TT && emp 
|--
  “ (ChessCostPrefix sorted (i + 1) (odd + retval) (even + retval_2)) ” &&
  “ ((even + retval_2) <= (100 * (i + 1))) ” &&
  “ ((0 : Int) <= (even + retval_2)) ” &&
  “ ((odd + retval) <= (100 * (i + 1))) ” &&
  “ ((0 : Int) <= (odd + retval)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro positions half sorted i odd even retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hb:=distance_bounds (Znth i sorted 0) i half ⟨H12,H3⟩ (H9 i ⟨H12,H3⟩) H5
  rw[abs_bridge] at H1
  change retval_2=|Znth i sorted 0-(2*i+2)| at H1
  rw[abs_bridge] at H2
  change retval=|Znth i sorted 0-(2*i+1)| at H2
  have hp:=prefix_step sorted i odd even H12 H18
  rw[←H1,←H2] at hp
  intro state hh
  refine ⟨hp,?_,?_,?_,?_,hh.2⟩ <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (naive_C_Rules.IntArray.full p half sorted)
|--
  EX p_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions odd) ” &&
  “ (Permutation positions p_after) ”
  &&  (naive_C_Rules.IntArray.full p half p_after)
) ∨
(
forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions odd) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro positions half sorted i odd even H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hi:i=half:=by omega
  subst i
  have hb:=perm_bounds H9.symm half 1 (2*half) H7 H8
  have hs:=prefix_spec positions sorted half odd even (by omega) H6.symm hb H5.2 H9 H10 H17
  rw[min_eq_left (by omega)] at hs
  intro state hh
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (naive_C_Rules.IntArray.full p half sorted)
|--
  EX p_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions even) ” &&
  “ (Permutation positions p_after) ”
  &&  (naive_C_Rules.IntArray.full p half p_after)
) ∨
(
forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions even) ”
  &&  emp
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  intro positions half sorted i odd even H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hi:i=half:=by omega
  subst i
  have hb:=perm_bounds H9.symm half 1 (2*half) H7 H8
  have hs:=prefix_spec positions sorted half odd even (by omega) H6.symm hb H5.2 H9 H10 H17
  rw[min_eq_right H1] at hs
  intro state hh
  exact ⟨hs,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_proof_manual
