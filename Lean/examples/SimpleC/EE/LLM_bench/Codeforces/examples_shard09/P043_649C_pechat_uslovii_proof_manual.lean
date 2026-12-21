import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
)

theorem proof_of_solver_safety_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_safety_wit_6 := by
  change canonical_solver_safety_wit_6
  unfold canonical_solver_safety_wit_6
  right
  intro page_counts a n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hp:=H13 i ⟨H6,H2⟩
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hqnon:0≤Z.quot (Znth i sorted_pages 0) 2 := by rw[hq];omega
  entailer!
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hv:valid_object SacContext.arch (&("x")) (Int.ofNat 8) 4 ∧ valid_signed_value 8 x_2 := by assumption
  have hb:=hv.2
  change -9223372036854775808≤x_2 ∧ x_2<9223372036854775808 at hb
  omega

private noncomputable def canonical_solver_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  right
  intro page_counts a n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hp:=H13 i ⟨H6,H2⟩
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H1
  intro state hh
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_safety_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * x_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * x_2)) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * x_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * x_2)) ”
)

theorem proof_of_solver_safety_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_safety_wit_8 := by
  change canonical_solver_safety_wit_8
  unfold canonical_solver_safety_wit_8
  right
  intro page_counts a n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hp:=H13 i ⟨H6,H2⟩
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H1
  intro state hh
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) ”
)

theorem proof_of_solver_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_safety_wit_10 := by
  change canonical_solver_safety_wit_10
  unfold canonical_solver_safety_wit_10
  right
  intro page_counts a n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hp:=H13 i ⟨H6,H2⟩
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H1
  intro state hh
  constructor <;> change _≤_ <;> rw[hq] <;> omega

private noncomputable def canonical_solver_safety_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (naive_C_Rules.IntArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
)

theorem proof_of_solver_safety_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_safety_wit_11 := by
  change canonical_solver_safety_wit_11
  unfold canonical_solver_safety_wit_11
  right
  intro page_counts a n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hp:=H13 i ⟨H6,H2⟩
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H1
  intro state hh
  constructor <;> change _≤_ <;> rw[hq] <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  (naive_C_Rules.IntArray.full a n l1)
|--
  EX sorted_pages : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= x) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages) ” &&
  “ (PrefixResourceState sorted_pages x y (0 : Int) x y) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  TT && emp 
|--
  “ (PrefixResourceState l1 x y (0 : Int) x y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= 10000))) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro page_counts n x y l1 H1 H2 H3 H4 H5 H6 H7 H8
  have hb:=permutation_bounds page_counts l1 n 1 10000 H8.symm H7 H1
  intro state hh
  exact ⟨prefix_initial l1 x y,hb.2,hb.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - x_2)) ” &&
  “ ((x_2 - x_2) <= x) ” &&
  “ ((0 : Int) <= (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))) ” &&
  “ ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - x_2) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - x_2) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hp:=H15 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  intro state hh
  refine ⟨?_,hh.2⟩
  change PrefixResourceState _ _ _ _ _ _
  rw[Int.sub_self]
  apply prefix_step sorted_pages x y i x_2 y_2 0 _ (by omega) H18
  intro suffix
  exact all_scarce _ suffix x_2 y_2 hp.1 H11 H13 (by rw[hq] at H3;exact H3) H1

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ” &&
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= x) ” &&
  “ ((0 : Int) <= (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))) ” &&
  “ ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))) ” &&
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= x) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hp:=H15 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  intro state hh
  refine ⟨?_,?_,hh.2⟩
  · change PrefixResourceState _ _ _ _ _ _
    rw[hq]
    rw[hq] at H1 H3
    apply prefix_step sorted_pages x y i x_2 y_2 _ _ (by omega) H18
    intro suffix
    exact all_resource_step _ suffix x_2 y_2 _ _ (by omega) H11 H13 (by omega) (by omega) H3 H1 (by omega) (by omega)
  · change x_2-Z.quot (Znth i sorted_pages 0) 2≤x
    rw[hq];omega

private noncomputable def canonical_solver_entail_wit_2_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1)) ” &&
  “ (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) <= x) ” &&
  “ ((0 : Int) <= y_2) ” &&
  “ (y_2 <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) y_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) y_2) ” &&
  “ (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) <= x) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_2_3 := by
  change canonical_solver_entail_wit_2_3
  unfold canonical_solver_entail_wit_2_3
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hp:=H17 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  intro state hh
  have hy:y_2=0 := by omega
  rw[hq] at H1 H2 H5
  refine ⟨?_,?_,hh.2⟩
  · change PrefixResourceState _ _ _ _ _ _
    rw[hq,hy]
    rw[hy] at H20
    apply prefix_step sorted_pages x y i x_2 0 _ 0 (by omega) H20
    intro suffix
    exact all_odd _ suffix x_2 hp.1 H13 H2 (by omega)
  · change x_2-Z.quot (Znth i sorted_pages 0) 2-1≤x
    rw[hq];omega

private noncomputable def canonical_solver_entail_wit_2_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - x_2)) ” &&
  “ ((x_2 - x_2) <= x) ” &&
  “ ((0 : Int) <= y_2) ” &&
  “ (y_2 <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - x_2) y_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - x_2) y_2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_2_4 := by
  change canonical_solver_entail_wit_2_4
  unfold canonical_solver_entail_wit_2_4
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hp:=H14 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H2
  exact False.elim (by omega)

private noncomputable def canonical_solver_entail_wit_2_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ” &&
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= x) ” &&
  “ ((0 : Int) <= y_2) ” &&
  “ (y_2 <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) y_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) y_2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_2_5 := by
  change canonical_solver_entail_wit_2_5
  unfold canonical_solver_entail_wit_2_5
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hp:=H14 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  intro state hh
  rw[hq] at H1 H2
  refine ⟨?_,hh.2⟩
  change PrefixResourceState _ _ _ _ _ _
  rw[hq]
  have hzero:Znth i sorted_pages 0-2*(Znth i sorted_pages 0/2)=0 := by omega
  have hhstep:=prefix_step sorted_pages x y i x_2 y_2 (x_2-Znth i sorted_pages 0/2) (y_2-0) (by omega) H17 (by
    intro suffix
    exact all_resource_step _ suffix x_2 y_2 _ 0 (by omega) H10 H12 (by omega) (le_refl 0) H2 H12 (by omega) (by omega))
  simpa only[Int.sub_zero] using hhstep

private noncomputable def canonical_solver_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_3_1 := by
  change canonical_solver_entail_wit_3_1
  unfold canonical_solver_entail_wit_3_1
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hi:i=Zlength sorted_pages := by omega
  rw[hi] at H15
  intro state hh
  refine ⟨?_,hh.2⟩
  change Spec page_counts x y i
  rw[hi]
  exact spec_complete page_counts sorted_pages x y x_2 y_2 H8 H10 H13 H15

private noncomputable def canonical_solver_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_3_2 := by
  change canonical_solver_entail_wit_3_2
  unfold canonical_solver_entail_wit_3_2
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hp:=H16 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H1 H3
  exact False.elim (by omega)

private noncomputable def canonical_solver_entail_wit_3_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_3_3 := by
  change canonical_solver_entail_wit_3_3
  unfold canonical_solver_entail_wit_3_3
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hp:=H16 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  intro state hh
  refine ⟨?_,hh.2⟩
  exact spec_stop page_counts sorted_pages x y i x_2 y_2 (by omega) H12 H14 H17 H18 H19 (single_infeasible _ x_2 y_2 (by omega))

private noncomputable def canonical_solver_entail_wit_3_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - x_2) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - x_2) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_3_4 := by
  change canonical_solver_entail_wit_3_4
  unfold canonical_solver_entail_wit_3_4
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hp:=H17 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H5
  exact False.elim (by omega)

private noncomputable def canonical_solver_entail_wit_3_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (naive_C_Rules.IntArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (naive_C_Rules.IntArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal.solver_entail_wit_3_5 := by
  change canonical_solver_entail_wit_3_5
  unfold canonical_solver_entail_wit_3_5
  right
  intro page_counts n x y sorted_pages i served x_2 y_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hp:=H17 i (by omega)
  have hq:Z.quot (Znth i sorted_pages 0) 2=Znth i sorted_pages 0/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq] at H1 H2 H5
  intro state hh
  refine ⟨?_,hh.2⟩
  exact spec_stop page_counts sorted_pages x y i x_2 y_2 (by omega) H13 H15 H18 H19 H20 (single_infeasible _ x_2 y_2 (by omega))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_proof_manual
