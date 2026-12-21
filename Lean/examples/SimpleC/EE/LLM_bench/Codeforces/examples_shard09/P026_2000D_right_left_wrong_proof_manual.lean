import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_safety_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_safety_wit_8 := by
  change canonical_solver_safety_wit_8
  unfold canonical_solver_safety_wit_8
  right
  intro values directions a s n pre «prefix» i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have hp:=prefix_value_bounds values «prefix» i (by omega) H11 (fun j hj=>H4 j (by omega))
  have hv:=H4 i ⟨H8,H1⟩
  simp only[Int.sub_zero]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_21 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
)

theorem proof_of_solver_safety_wit_21 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_safety_wit_21 := by
  change canonical_solver_safety_wit_21
  unfold canonical_solver_safety_wit_21
  right
  intro values directions a s n pre «prefix» l r score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  rw[prefix_difference values «prefix» l r (by omega) H10]
  have hb:=interval_bounds values l r (by omega) (fun j hj=>H6 j (by omega))
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_22 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  “ (((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  “ (((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_safety_wit_22 := by
  change canonical_solver_safety_wit_22
  unfold canonical_solver_safety_wit_22
  right
  intro values directions a s n pre «prefix» l r score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  rw[prefix_difference values «prefix» l r (by omega) H10]
  have hb:=interval_bounds values l r (by omega) (fun j hj=>H6 j (by omega))
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array.undef_seg pre 1 (n + 1))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
|--
  EX «prefix» : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix values «prefix») ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((0 : Int) + 1) «prefix»)
  ** (naive_C_Rules.Int64Array.undef_seg pre ((0 : Int) + 1) (n + 1))
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) (pre : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
|--
  EX «prefix» : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix values «prefix») ”
  &&  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((0 : Int) + 1) «prefix»)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values directions n pre H1 H2 H3 H4 H5 H6 H7 H8
  sep_apply (naive_C_Rules.Int64Array.seg_single pre 0 0)
  intro state hh
  exact ⟨[0],H3,H4,H5,H6,H7,H8,(by change (0:Int) ≤ 0;omega),(by change 0 ≤ n;omega),rfl,prefix_initial values,hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (prefix_2)) = ((i + 1) + 1)) ” &&
  “ (PrefixSumsPrefix values prefix_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) prefix_2)
  ** (naive_C_Rules.Int64Array.undef_seg pre ((i + 1) + 1) (n + 1))
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  TT && emp 
|--
  “ (PrefixSumsPrefix values («prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((«prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))) = ((i + 1) + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values directions n «prefix» i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  simp only[Int.sub_zero]
  intro state hh
  exact ⟨prefix_append values «prefix» i (by omega) H10 H11,(by change Zlength («prefix»++[Znth i «prefix» 0+Znth i values 0])=i+1+1;rw[Zlength_app,Zlength_cons,Zlength_nil,H10];omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (naive_C_Rules.Int64Array.undef_seg pre (i + 1) (n + 1))
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  TT && emp 
|--
  “ (PrefixSums values «prefix») ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values directions n «prefix» i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  exact ⟨prefix_complete values «prefix» (by omega) H11,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= ((n - 1) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2000000000000000) ” &&
  “ (GreedyProgress values directions (0 : Int) (n - 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions (0 : Int) (n - 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro values directions n «prefix» H1 H2 H3 H4 H5 H6 H7
  have hs:=greedy_initial values directions
  rw[H6] at hs
  intro state hh
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) ≠ 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= (l + 1)) ” &&
  “ ((l + 1) < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ ((l + 1) <= r) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions (l + 1) r score) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) ≠ 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions (l + 1) r score) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro values directions n «prefix» l r score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  exact ⟨greedy_skip_left values directions l r score H10 H1 H17,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth r directions (0 : Int)) ≠ 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) < n) ” &&
  “ (l <= (r - 1)) ” &&
  “ ((l < (r - 1)) -> ((Znth l directions (0 : Int)) = 76)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l (r - 1) score) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth r directions (0 : Int)) ≠ 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions l (r - 1) score) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro values directions n «prefix» l r score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro state hh
  exact ⟨greedy_skip_right values directions l r score H1 H18,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.IntArray.full a n values)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= (l + 1)) ” &&
  “ ((l + 1) < n) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) < n) ” &&
  “ ((l + 1) <= ((r - 1) + 1)) ” &&
  “ ((0 : Int) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ” &&
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 2000000000000000) ” &&
  “ (GreedyProgress values directions (l + 1) (r - 1) (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions (l + 1) (r - 1) (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ” &&
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 2000000000000000) ” &&
  “ ((0 : Int) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_entail_wit_9_1 := by
  change canonical_solver_entail_wit_9_1
  unfold canonical_solver_entail_wit_9_1
  right
  intro values directions n «prefix» l r score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  rw[prefix_difference values «prefix» l r (by omega) H10]
  have hs:=greedy_take values directions l r score ⟨H11,H1,by omega,H16 H1,H2⟩ H19
  have hb:=greedy_score_bound values directions (l+1) (r-1) _ (by omega) (by omega) hs (fun j hj=>H6 j (by omega))
  intro state hh
  exact ⟨hs,hb.2,hb.1,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1))) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib.Spec  values directions score) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.CharArray.full s n directions)
  ** (naive_C_Rules.Int64Array.full_shape pre (n + 1))
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1))) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) «prefix»)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib.Spec  values directions score) ”
  &&  (naive_C_Rules.Int64Array.full_shape pre (n + 1))
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values directions n pre «prefix» l r score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hs:=greedy_final values directions l r score (by omega) ⟨H1,H13⟩ H16 (fun j hj=>by have hv:=H4 j (by omega);omega) (fun j hj=>H5 j (by omega))
  intro state hh
  exact ⟨hs,naive_C_Rules.Int64Array.full_to_full_shape pre (n+1) «prefix» state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_proof_manual
