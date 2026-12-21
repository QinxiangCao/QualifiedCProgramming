import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_solver_safety_wit_137 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_137 := by
  intro text qs ql_data qr_data qk_data s w m ql qr qk out1 out2 prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default
  intro PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  intro _ _
  change a + 1 ≤ 2147483647 ∧ -2147483648 ≤ a + 1
  omega

theorem proof_of_solver_safety_wit_141 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_141 := by
  intro text qs ql_data qr_data qk_data s w m ql qr qk out1 out2 prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default
  intro PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  intro _ _
  change a + 1 ≤ 2147483647 ∧ -2147483648 ≤ a + 1
  omega

theorem proof_of_solver_safety_wit_160 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_160 := by
  LLM_pre_process (omega)
  rename_i hm _ _ _ _ _ _ _ _
  have hm_max : m < 2147483648 := hm.2.2
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_solver_safety_wit_162 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_162 := by
  LLM_pre_process (omega)
  rename_i hm _ _ _ _ _ _ _ _
  have hm_max : m < 2147483648 := hm.2.2
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega




set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem repeat_length (x n:Int) (hn:0 ≤ n):Zlength (repeat_Z x n)=n := by
  unfold Zlength repeat_Z
  rw[List.length_replicate]
  exact Int.toNat_of_nonneg hn

private noncomputable def canonical_solver_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  “ ((((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48)) ”
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  “ ((((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48)) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  right
  intro text qs ql_data qr_data qk_data s w m ql qr qk out1 out2 prefix_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hc:Znth i (SimpleC.stdlib.string_lib.c_string text) 0=Znth i text 48:=by
    rw[SimpleC.stdlib.string_lib.c_string_Znth_inside text i 0 (by change 0 ≤ i ∧ i< Zlength text;omega)]
    exact Znth_indep text i 0 48 (by omega)
  have hc0:=H10 i (by omega)
  rw[Znth_indep text i 0 48 (by omega)] at hc0
  have hb:=H20 i (by omega)
  rw[hc]
  intro state hh
  constructor <;> change _ ≤ _ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  “ (((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  “ (((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_8 := by
  change canonical_solver_safety_wit_8
  unfold canonical_solver_safety_wit_8
  right
  intro text qs ql_data qr_data qk_data s w m ql qr qk out1 out2 prefix_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hc:Znth i (SimpleC.stdlib.string_lib.c_string text) 0=Znth i text 48:=by
    rw[SimpleC.stdlib.string_lib.c_string_Znth_inside text i 0 (by change 0 ≤ i ∧ i< Zlength text;omega)]
    exact Znth_indep text i 0 48 (by omega)
  have hc0:=H10 i (by omega)
  rw[Znth_indep text i 0 48 (by omega)] at hc0
  have hb:=H20 i (by omega)
  rw[hc]
  intro state hh
  constructor <;> change _ ≤ _ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_27 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((i + w) <= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= ((n - w) + 1))) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w i position_values)) ,
  (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ (((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((i + w) <= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= ((n - w) + 1))) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w i position_values)) ,
  (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ (((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_27 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_27 := by
  change canonical_solver_safety_wit_27
  unfold canonical_solver_safety_wit_27
  right
  intro text qs ql_data qr_data qk_data s w m ql qr qk out1 out2 prefix_values position_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hb:=H21 i (i+w) (by omega)
  intro state hh
  constructor <;> change _ ≤ _ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_62 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (z < m)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z <= m)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH23 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** ((( &( "v" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** ((( &( "k" ) )) # Int |-> ((Znth z qk_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** ((( &( "r" ) )) # Int |-> ((Znth z qr_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "l" ) )) # Int |-> ((Znth z ql_data (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ (((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (z < m)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z <= m)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH23 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** ((( &( "v" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** ((( &( "k" ) )) # Int |-> ((Znth z qk_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** ((( &( "r" ) )) # Int |-> ((Znth z qr_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "l" ) )) # Int |-> ((Znth z ql_data (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ (((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_62 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_safety_wit_62 := by
  change canonical_solver_safety_wit_62
  unfold canonical_solver_safety_wit_62
  right
  intro text qs ql_data qr_data qk_data s w m ql qr qk out1 out2 prefix_values position_values out1_prefix out2_prefix n pre z __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hq:=H15 z (by omega)
  have hb:=H21 (Znth z ql_data 0-1) (Znth z qr_data 0) (by omega)
  intro state hh
  constructor <;> change _ ≤ _ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (text)))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  text)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((Znth i ql_data (0 : Int)) = (ztriple_1 ((Znth i qs __default)))) ∧ ((Znth i qr_data (0 : Int)) = (ztriple_2 ((Znth i qs __default))))) ∧ ((Znth i qk_data (0 : Int)) = (ztriple_3 ((Znth i qs __default))))) ∧ (1 <= (Znth i ql_data (0 : Int)))) ∧ ((Znth i ql_data (0 : Int)) <= (Znth i qr_data (0 : Int)))) ∧ ((Znth i qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth i qk_data (0 : Int)))) ∧ ((Znth i qk_data (0 : Int)) < 9)))) ,
  (naive_C_Rules.IntArray.full retval_2 (retval + 1) ((@repeat_Z Int) ((0 : Int)) ((retval + 1))))
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  EX prefix_values : (List Int),
  “ (retval = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (((@Zlength Int) (prefix_values)) = (retval + 1)) ” &&
  “ (DigitPrefixSums text prefix_values (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j <= (0 : Int))) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full retval_2 (retval + 1) prefix_values)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (text)))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  text)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((Znth i ql_data (0 : Int)) = (ztriple_1 ((Znth i qs __default)))) ∧ ((Znth i qr_data (0 : Int)) = (ztriple_2 ((Znth i qs __default))))) ∧ ((Znth i qk_data (0 : Int)) = (ztriple_3 ((Znth i qs __default))))) ∧ (1 <= (Znth i ql_data (0 : Int)))) ∧ ((Znth i ql_data (0 : Int)) <= (Znth i qr_data (0 : Int)))) ∧ ((Znth i qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth i qk_data (0 : Int)))) ∧ ((Znth i qk_data (0 : Int)) < 9)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j <= (0 : Int))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) ((retval + 1))) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) ((retval + 1))) (0 : Int)) <= (9 * j)))) ” &&
  “ (DigitPrefixSums text ((@repeat_Z Int) ((0 : Int)) ((retval + 1))) (0 : Int)) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) ((retval + 1))))) = (retval + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro text qs ql_data qr_data qk_data w m retval retval_2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro state hh
  refine ⟨?_,prefix_initial text (retval+1),?_,hh.2⟩
  · intro j hj;change 0 ≤ j ∧ j ≤ 0 at hj
    have he:j=0:=by omega
    subst j
    have hz:Znth 0 (repeat_Z (0:Int) (retval+1)) 0=0:=Znth_repeat 0 (retval+1).toNat 0
    change 0 ≤ Znth 0 (repeat_Z (0:Int) (retval+1)) 0 ∧ Znth 0 (repeat_Z (0:Int) (retval+1)) 0 ≤ 9*0
    rw[hz]
    exact ⟨le_refl _,le_refl _⟩
  · exact repeat_length 0 (retval+1) (by omega)

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  (naive_C_Rules.IntArray.full pre (n + 1) ((@replace_Znth Int) ((i + 1)) ((((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48)) (prefix_values)))
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  EX prefix_values_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (DigitPrefixSums text prefix_values_2 (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j <= (i + 1))) -> (((0 : Int) <= (Znth j prefix_values_2 (0 : Int))) ∧ ((Znth j prefix_values_2 (0 : Int)) <= (9 * j)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j <= (i + 1))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((i + 1)) ((((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48)) (prefix_values)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((i + 1)) ((((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48)) (prefix_values)) (0 : Int)) <= (9 * j)))) ” &&
  “ (DigitPrefixSums text ((@replace_Znth Int) ((i + 1)) ((((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48)) (prefix_values)) (i + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((i + 1)) ((((Znth i prefix_values (0 : Int)) + (Znth i ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int))) - 48)) (prefix_values)))) = (n + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro text qs ql_data qr_data qk_data w m prefix_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hd:Forall (fun c:Int=>48 ≤ c ∧ c ≤ 57) text:=(Forall_Znth _ 0 text).mpr H10
  have hc:Znth i (SimpleC.stdlib.string_lib.c_string text) 0=Znth i text 48:=by
    rw[SimpleC.stdlib.string_lib.c_string_Znth_inside text i 0 (by change 0 ≤ i ∧ i< Zlength text;omega)]
    exact Znth_indep text i 0 48 (by omega)
  have hp:=prefix_update text prefix_values i (by omega) (by omega) H19
  rw[hc]
  intro state hh
  refine ⟨?_,hp,?_,hh.2⟩
  · intro j hj;change 0 ≤ j ∧ j ≤ i+1 at hj
    rw[hp j hj]
    exact prefix_value_bounds text j (by omega) hd
  · rw[Zlength_replace_Znth];exact H18

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  (naive_C_Rules.IntArray.undef_full ( &( "pos" ) ) 18)
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.seg ( &( "pos" ) ) (0 : Int) (2 * (0 : Int)) ((@repeat_Z Int) ((-1)) ((2 * (0 : Int)))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "pos" ) ) (2 * (0 : Int)) 18)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j <= i)) -> (((0 : Int) <= (Znth j prefix_values (0 : Int))) ∧ ((Znth j prefix_values (0 : Int)) <= (9 * j))))) ,
  (naive_C_Rules.IntArray.undef_full ( &( "pos" ) ) 18)
|--
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (DigitPrefixSums text prefix_values n) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "pos" ) ) (0 : Int) (2 * (0 : Int)) ((@repeat_Z Int) ((-1)) ((2 * (0 : Int)))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "pos" ) ) (2 * (0 : Int)) 18)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro text qs ql_data qr_data qk_data w m prefix_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hd:Forall (fun c:Int=>48 ≤ c ∧ c ≤ 57) text:=(Forall_Znth _ 0 text).mpr H10
  have he:i=n:=by omega
  subst i
  have hp:∀lo hi,((0 ≤ lo ∧ lo ≤ hi) ∧ hi ≤ n) → 0 ≤ Znth hi prefix_values 0-Znth lo prefix_values 0 ∧ Znth hi prefix_values 0-Znth lo prefix_values 0 ≤ 9*(hi-lo):=by
    intro lo hi hb
    exact prefix_difference_bounds text prefix_values n lo hi H2 H19 ⟨hb.1.1,hb.1.2,hb.2⟩ hd
  change naive_C_Rules.IntArray.undef_full _ 18 |-- “ _ ” && “ _ ” && naive_C_Rules.IntArray.seg _ 0 0 [] ** naive_C_Rules.IntArray.undef_seg _ 0 18
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("pos")) 18)
  rel_rw[naive_C_Rules.IntArray.seg_empty]
  entailer!
  all_goals assumption

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (r : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (r < 9)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 9)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values n)) (PreH20 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) ,
  (naive_C_Rules.IntArray.seg ( &( "pos" ) ) (0 : Int) (((2 * r) + 1) + 1) ((((@repeat_Z Int) ((-1)) ((2 * r))) ++ ((-1) :: (@List.nil Int))) ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "pos" ) ) (((2 * r) + 1) + 1) 18)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.seg ( &( "pos" ) ) (0 : Int) (2 * (r + 1)) ((@repeat_Z Int) ((-1)) ((2 * (r + 1)))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "pos" ) ) (2 * (r + 1)) 18)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (r : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (r < 9)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 9)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values n)) (PreH20 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) ,
  (naive_C_Rules.IntArray.seg ( &( "pos" ) ) (0 : Int) (((2 * r) + 1) + 1) ((((@repeat_Z Int) ((-1)) ((2 * r))) ++ ((-1) :: (@List.nil Int))) ++ ((-1) :: (@List.nil Int))))
|--
  (naive_C_Rules.IntArray.seg ( &( "pos" ) ) (0 : Int) (2 * (r + 1)) ((@repeat_Z Int) ((-1)) ((2 * (r + 1)))))
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro text qs ql_data qr_data qk_data w m prefix_values n pre r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have he:2*r+1+1=2*(r+1):=by ring
  have hl:(repeat_Z (-1:Int) (2*r)++[-1])++[-1]=repeat_Z (-1) (2*(r+1)):=by
    change (List.replicate (2*r).toNat (-1:Int)++[-1])++[-1]=List.replicate (2*(r+1)).toNat (-1)
    rw[show (2*(r+1)).toNat=(2*r).toNat+2 by omega,List.replicate_add,List.append_assoc]
    rfl
  rw[he,hl]
  exact fun state hh=>hh

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (r : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (r >= 9)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 9)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values n)) (PreH20 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.seg ( &( "pos" ) ) (0 : Int) (2 * r) ((@repeat_Z Int) ((-1)) ((2 * r))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "pos" ) ) (2 * r) 18)
|--
  EX prefix_values_2 : (List Int), EX position_values : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n - w) + 1)) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w (0 : Int) position_values) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (n : Int) (pre : Int) (r : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (r >= 9)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 9)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (DigitPrefixSums text prefix_values n)) (PreH20 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) ,
  TT && emp 
|--
  “ (FlatPositionsPrefix text w (0 : Int) ((@repeat_Z Int) ((-1)) ((2 * r)))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((-1)) ((2 * r))))) = 18) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro text qs ql_data qr_data qk_data w m prefix_values n pre r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have he:r=9:=by omega
  subst r
  intro state hh
  exact ⟨flat_initial text w,repeat_length (-1) 18 (by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((i + w) <= n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= ((n - w) + 1))) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w i position_values)) ,
  (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "r" ) )) # Int |-> ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) ” &&
  “ ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (w <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (w >= INT_MIN) ” &&
  “ ((i + w) <= n) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((n - w) + 1)) ” &&
  “ (((@Zlength Int) (prefix_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w i position_values) ”
  &&  ((( &( "r" ) )) # Int |-> ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (w <= INT_MAX)) (PreH5 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (w >= INT_MIN)) (PreH10 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) >= INT_MIN)) (PreH11 : ((i + w) <= n)) (PreH12 : (n = ((@Zlength Int) (text)))) (PreH13 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH14 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH15 : (pre ≠ (0 : Int))) (PreH16 : (2 <= ((@Zlength Int) (text)))) (PreH17 : (((@Zlength Int) (text)) <= 200000)) (PreH18 : (1 <= w)) (PreH19 : (w < ((@Zlength Int) (text)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH21 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH22 : (((@Zlength Int) (ql_data)) = m)) (PreH23 : (((@Zlength Int) (qr_data)) = m)) (PreH24 : (((@Zlength Int) (qk_data)) = m)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= ((n - w) + 1))) (PreH28 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH29 : (((@Zlength Int) (position_values)) = 18)) (PreH30 : (DigitPrefixSums text prefix_values n)) (PreH31 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH32 : (FlatPositionsPrefix text w i position_values)) ,
  TT && emp 
|--
  “ ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9) ” &&
  “ ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hb:=H31 i (i+w) (by omega)
  rw[rem_nonneg _ hb.1]
  intro state hh
  exact ⟨Int.emod_lt_of_pos _ (by omega),Int.emod_nonneg _ (by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) (PreH3 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (i >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (w >= INT_MIN)) (PreH12 : ((i + w) <= n)) (PreH13 : (n = ((@Zlength Int) (text)))) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH15 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH16 : (pre ≠ (0 : Int))) (PreH17 : (2 <= ((@Zlength Int) (text)))) (PreH18 : (((@Zlength Int) (text)) <= 200000)) (PreH19 : (1 <= w)) (PreH20 : (w < ((@Zlength Int) (text)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH22 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH23 : (((@Zlength Int) (ql_data)) = m)) (PreH24 : (((@Zlength Int) (qr_data)) = m)) (PreH25 : (((@Zlength Int) (qk_data)) = m)) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= ((n - w) + 1))) (PreH29 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH30 : (((@Zlength Int) (position_values)) = 18)) (PreH31 : (DigitPrefixSums text prefix_values n)) (PreH32 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH33 : (FlatPositionsPrefix text w i position_values)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 ((@replace_Znth Int) ((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) ((i + 1)) (position_values)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((n - w) + 1)) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w (i + 1) position_values_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) (PreH3 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (w <= INT_MAX)) (PreH8 : (i >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (w >= INT_MIN)) (PreH12 : ((i + w) <= n)) (PreH13 : (n = ((@Zlength Int) (text)))) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH15 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH16 : (pre ≠ (0 : Int))) (PreH17 : (2 <= ((@Zlength Int) (text)))) (PreH18 : (((@Zlength Int) (text)) <= 200000)) (PreH19 : (1 <= w)) (PreH20 : (w < ((@Zlength Int) (text)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH22 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH23 : (((@Zlength Int) (ql_data)) = m)) (PreH24 : (((@Zlength Int) (qr_data)) = m)) (PreH25 : (((@Zlength Int) (qk_data)) = m)) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= ((n - w) + 1))) (PreH29 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH30 : (((@Zlength Int) (position_values)) = 18)) (PreH31 : (DigitPrefixSums text prefix_values n)) (PreH32 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH33 : (FlatPositionsPrefix text w i position_values)) ,
  TT && emp 
|--
  “ (FlatPositionsPrefix text w (i + 1) ((@replace_Znth Int) ((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) ((i + 1)) (position_values))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) ((i + 1)) (position_values)))) = 18) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  have hb:=H32 i (i+w) (by omega)
  have hv:=decimal_prefix_mod text prefix_values n i (i+w) H13 H31 (by omega)
  have he:Z.rem (Znth (i+w) prefix_values 0-Znth i prefix_values 0) 9=DecimalSub text i (i+w-1)%9:=(rem_nonneg _ hb.1).trans hv.symm
  let rr:=Z.rem (Znth (i+w) prefix_values 0-Znth i prefix_values 0) 9
  have hr:0 ≤ rr ∧ rr<9:=by dsimp only[rr];rw[rem_nonneg _ hb.1];exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hd1:Znth (2*rr) position_values (-1)=Znth (2*rr) position_values 0:=Znth_indep _ _ _ _ (by omega)
  have hd2:Znth (2*rr+1) position_values (-1)=Znth (2*rr+1) position_values 0:=Znth_indep _ _ _ _ (by omega)
  have hp:=flat_insert_first text w i rr position_values H30 hr (by omega) (by omega) H33 (by rw[hd1];change _< _;omega) he.symm
  intro state hh
  exact ⟨hp,by rw[Zlength_replace_Znth];exact H30,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) + 1) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) (PreH4 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (w <= INT_MAX)) (PreH9 : (i >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (w >= INT_MIN)) (PreH13 : ((i + w) <= n)) (PreH14 : (n = ((@Zlength Int) (text)))) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH16 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH17 : (pre ≠ (0 : Int))) (PreH18 : (2 <= ((@Zlength Int) (text)))) (PreH19 : (((@Zlength Int) (text)) <= 200000)) (PreH20 : (1 <= w)) (PreH21 : (w < ((@Zlength Int) (text)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH23 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH24 : (((@Zlength Int) (ql_data)) = m)) (PreH25 : (((@Zlength Int) (qr_data)) = m)) (PreH26 : (((@Zlength Int) (qk_data)) = m)) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= ((n - w) + 1))) (PreH30 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH31 : (((@Zlength Int) (position_values)) = 18)) (PreH32 : (DigitPrefixSums text prefix_values n)) (PreH33 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH34 : (FlatPositionsPrefix text w i position_values)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 ((@replace_Znth Int) (((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) + 1)) ((i + 1)) (position_values)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((n - w) + 1)) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w (i + 1) position_values_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) + 1) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((Znth (2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) (PreH4 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (w <= INT_MAX)) (PreH9 : (i >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (w >= INT_MIN)) (PreH13 : ((i + w) <= n)) (PreH14 : (n = ((@Zlength Int) (text)))) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH16 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH17 : (pre ≠ (0 : Int))) (PreH18 : (2 <= ((@Zlength Int) (text)))) (PreH19 : (((@Zlength Int) (text)) <= 200000)) (PreH20 : (1 <= w)) (PreH21 : (w < ((@Zlength Int) (text)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH23 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH24 : (((@Zlength Int) (ql_data)) = m)) (PreH25 : (((@Zlength Int) (qr_data)) = m)) (PreH26 : (((@Zlength Int) (qk_data)) = m)) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= ((n - w) + 1))) (PreH30 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH31 : (((@Zlength Int) (position_values)) = 18)) (PreH32 : (DigitPrefixSums text prefix_values n)) (PreH33 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH34 : (FlatPositionsPrefix text w i position_values)) ,
  TT && emp 
|--
  “ (FlatPositionsPrefix text w (i + 1) ((@replace_Znth Int) (((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) + 1)) ((i + 1)) (position_values))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) + 1)) ((i + 1)) (position_values)))) = 18) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hb:=H33 i (i+w) (by omega)
  have hv:=decimal_prefix_mod text prefix_values n i (i+w) H14 H32 (by omega)
  have he:Z.rem (Znth (i+w) prefix_values 0-Znth i prefix_values 0) 9=DecimalSub text i (i+w-1)%9:=(rem_nonneg _ hb.1).trans hv.symm
  let rr:=Z.rem (Znth (i+w) prefix_values 0-Znth i prefix_values 0) 9
  have hr:0 ≤ rr ∧ rr<9:=by dsimp only[rr];rw[rem_nonneg _ hb.1];exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hd1:Znth (2*rr) position_values (-1)=Znth (2*rr) position_values 0:=Znth_indep _ _ _ _ (by omega)
  have hd2:Znth (2*rr+1) position_values (-1)=Znth (2*rr+1) position_values 0:=Znth_indep _ _ _ _ (by omega)
  have hp:=flat_insert_second text w i rr position_values H31 hr (by omega) (by omega) H34 (by rw[hd1];change _ ≤ _;omega) (by rw[hd2];change _< _;omega) he.symm
  intro state hh
  exact ⟨hp,by rw[Zlength_replace_Znth];exact H31,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) (PreH4 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (w <= INT_MAX)) (PreH9 : (i >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (w >= INT_MIN)) (PreH13 : ((i + w) <= n)) (PreH14 : (n = ((@Zlength Int) (text)))) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH16 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH17 : (pre ≠ (0 : Int))) (PreH18 : (2 <= ((@Zlength Int) (text)))) (PreH19 : (((@Zlength Int) (text)) <= 200000)) (PreH20 : (1 <= w)) (PreH21 : (w < ((@Zlength Int) (text)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH23 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH24 : (((@Zlength Int) (ql_data)) = m)) (PreH25 : (((@Zlength Int) (qr_data)) = m)) (PreH26 : (((@Zlength Int) (qk_data)) = m)) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= ((n - w) + 1))) (PreH30 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH31 : (((@Zlength Int) (position_values)) = 18)) (PreH32 : (DigitPrefixSums text prefix_values n)) (PreH33 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH34 : (FlatPositionsPrefix text w i position_values)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((n - w) + 1)) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w (i + 1) position_values_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (2 * (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : ((0 : Int) <= (Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9))) (PreH4 : ((Z.rem ((Znth (i + w) prefix_values (0 : Int)) - (Znth i prefix_values (0 : Int))) 9) < 9)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (w <= INT_MAX)) (PreH9 : (i >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (w >= INT_MIN)) (PreH13 : ((i + w) <= n)) (PreH14 : (n = ((@Zlength Int) (text)))) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH16 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH17 : (pre ≠ (0 : Int))) (PreH18 : (2 <= ((@Zlength Int) (text)))) (PreH19 : (((@Zlength Int) (text)) <= 200000)) (PreH20 : (1 <= w)) (PreH21 : (w < ((@Zlength Int) (text)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH23 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH24 : (((@Zlength Int) (ql_data)) = m)) (PreH25 : (((@Zlength Int) (qr_data)) = m)) (PreH26 : (((@Zlength Int) (qk_data)) = m)) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= ((n - w) + 1))) (PreH30 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH31 : (((@Zlength Int) (position_values)) = 18)) (PreH32 : (DigitPrefixSums text prefix_values n)) (PreH33 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH34 : (FlatPositionsPrefix text w i position_values)) ,
  TT && emp 
|--
  “ (FlatPositionsPrefix text w (i + 1) position_values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_7_3 := by
  change canonical_solver_entail_wit_7_3
  unfold canonical_solver_entail_wit_7_3
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hb:=H33 i (i+w) (by omega)
  have hv:=decimal_prefix_mod text prefix_values n i (i+w) H14 H32 (by omega)
  have he:Z.rem (Znth (i+w) prefix_values 0-Znth i prefix_values 0) 9=DecimalSub text i (i+w-1)%9:=(rem_nonneg _ hb.1).trans hv.symm
  let rr:=Z.rem (Znth (i+w) prefix_values 0-Znth i prefix_values 0) 9
  have hr:0 ≤ rr ∧ rr<9:=by dsimp only[rr];rw[rem_nonneg _ hb.1];exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hd1:Znth (2*rr) position_values (-1)=Znth (2*rr) position_values 0:=Znth_indep _ _ _ _ (by omega)
  have hd2:Znth (2*rr+1) position_values (-1)=Znth (2*rr+1) position_values 0:=Znth_indep _ _ _ _ (by omega)
  have hp:=flat_skip_full text w i rr position_values hr H34 (by rw[hd1];change _ ≤ _;omega) (by rw[hd2];change _ ≤ _;omega) he.symm
  intro state hh
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((i + w) > n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= ((n - w) + 1))) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w i position_values)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.undef_full out1 m)
  ** (naive_C_Rules.IntArray.undef_full out2 m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix : (List Int), EX out2_prefix : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs (0 : Int) out1_prefix out2_prefix) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) (0 : Int) out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 (0 : Int) m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) (0 : Int) out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 (0 : Int) m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (n : Int) (pre : Int) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((i + w) > n)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= ((n - w) + 1))) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w i position_values)) ,
  TT && emp 
|--
  “ (QueryOutputPrefix w text qs (0 : Int) (@List.nil Int) (@List.nil Int)) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values) ” &&
  “ ((0 : Int) <= m) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values n pre i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have he:i=n-w+1:=by omega
  subst i
  have hm:=Zlength_nonneg qs
  intro state hh
  exact ⟨output_zero text w qs,H22,by change 0 ≤ m;omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (z < m)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z <= m)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH23 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  ((( &( "best2" ) )) # Int |-> ((Z.shiftl 1 30)))
  ** ((( &( "best1" ) )) # Int |-> ((Z.shiftl 1 30)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** ((( &( "v" ) )) # Int |-> ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9)))
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** ((( &( "k" ) )) # Int |-> ((Znth z qk_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** ((( &( "r" ) )) # Int |-> ((Znth z qr_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "l" ) )) # Int |-> ((Znth z ql_data (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ ((0 : Int) <= (Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9)) ” &&
  “ ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) < 9) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (w <= INT_MAX) ” &&
  “ ((Znth z ql_data (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth z qr_data (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth z qk_data (0 : Int)) <= INT_MAX) ” &&
  “ ((Z.shiftl 1 30) <= INT_MAX) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (w >= INT_MIN) ” &&
  “ ((Znth z ql_data (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth z qr_data (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth z qk_data (0 : Int)) >= INT_MIN) ” &&
  “ ((Z.shiftl 1 30) >= INT_MIN) ” &&
  “ (z < m) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= m) ” &&
  “ (((@Zlength Int) (prefix_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix out2_prefix) ”
  &&  ((( &( "v" ) )) # Int |-> ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9)))
  ** ((( &( "best2" ) )) # Int |-> ((Z.shiftl 1 30)))
  ** ((( &( "best1" ) )) # Int |-> ((Z.shiftl 1 30)))
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** ((( &( "k" ) )) # Int |-> ((Znth z qk_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** ((( &( "r" ) )) # Int |-> ((Znth z qr_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "l" ) )) # Int |-> ((Znth z ql_data (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (z <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (w <= INT_MAX)) (PreH5 : ((Znth z ql_data (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth z qr_data (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth z qk_data (0 : Int)) <= INT_MAX)) (PreH8 : ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) <= INT_MAX)) (PreH9 : ((Z.shiftl 1 30) <= INT_MAX)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (w >= INT_MIN)) (PreH14 : ((Znth z ql_data (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth z qr_data (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth z qk_data (0 : Int)) >= INT_MIN)) (PreH17 : ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) >= INT_MIN)) (PreH18 : ((Z.shiftl 1 30) >= INT_MIN)) (PreH19 : (z < m)) (PreH20 : (n = ((@Zlength Int) (text)))) (PreH21 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH22 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH23 : (pre ≠ (0 : Int))) (PreH24 : (2 <= ((@Zlength Int) (text)))) (PreH25 : (((@Zlength Int) (text)) <= 200000)) (PreH26 : (1 <= w)) (PreH27 : (w < ((@Zlength Int) (text)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH29 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH30 : (((@Zlength Int) (ql_data)) = m)) (PreH31 : (((@Zlength Int) (qr_data)) = m)) (PreH32 : (((@Zlength Int) (qk_data)) = m)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH34 : ((0 : Int) <= z)) (PreH35 : (z <= m)) (PreH36 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH37 : (((@Zlength Int) (position_values)) = 18)) (PreH38 : (DigitPrefixSums text prefix_values n)) (PreH39 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH40 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH41 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  TT && emp 
|--
  “ ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) < 9) ” &&
  “ ((0 : Int) <= (Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hq:=H33 z (by omega)
  have hb:=H39 (Znth z ql_data 0-1) (Znth z qr_data 0) (by omega)
  rw[rem_nonneg _ hb.1]
  intro state hh
  exact ⟨Int.emod_lt_of_pos _ (by omega),Int.emod_nonneg _ (by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((0 : Int) <= (Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9))) (PreH2 : ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) < 9)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (w <= INT_MAX)) (PreH7 : ((Znth z ql_data (0 : Int)) <= INT_MAX)) (PreH8 : ((Znth z qr_data (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth z qk_data (0 : Int)) <= INT_MAX)) (PreH10 : ((Z.shiftl 1 30) <= INT_MAX)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (w >= INT_MIN)) (PreH15 : ((Znth z ql_data (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth z qr_data (0 : Int)) >= INT_MIN)) (PreH17 : ((Znth z qk_data (0 : Int)) >= INT_MIN)) (PreH18 : ((Z.shiftl 1 30) >= INT_MIN)) (PreH19 : (z < m)) (PreH20 : (n = ((@Zlength Int) (text)))) (PreH21 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH22 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH23 : (pre ≠ (0 : Int))) (PreH24 : (2 <= ((@Zlength Int) (text)))) (PreH25 : (((@Zlength Int) (text)) <= 200000)) (PreH26 : (1 <= w)) (PreH27 : (w < ((@Zlength Int) (text)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH29 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH30 : (((@Zlength Int) (ql_data)) = m)) (PreH31 : (((@Zlength Int) (qr_data)) = m)) (PreH32 : (((@Zlength Int) (qk_data)) = m)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH34 : ((0 : Int) <= z)) (PreH35 : (z <= m)) (PreH36 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH37 : (((@Zlength Int) (position_values)) = 18)) (PreH38 : (DigitPrefixSums text prefix_values n)) (PreH39 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH40 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH41 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 9) ” &&
  “ ((Znth z ql_data (0 : Int)) = (Znth z ql_data (0 : Int))) ” &&
  “ ((Znth z qr_data (0 : Int)) = (Znth z qr_data (0 : Int))) ” &&
  “ ((Znth z qk_data (0 : Int)) = (Znth z qk_data (0 : Int))) ” &&
  “ ((Znth z ql_data (0 : Int)) = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ ((Znth z qr_data (0 : Int)) = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ ((Znth z qk_data (0 : Int)) = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= (Znth z ql_data (0 : Int))) ” &&
  “ ((Znth z ql_data (0 : Int)) <= (Znth z qr_data (0 : Int))) ” &&
  “ ((Znth z qr_data (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= (Znth z qk_data (0 : Int))) ” &&
  “ ((Znth z qk_data (0 : Int)) < 9) ” &&
  “ ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) = (Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values_2 (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= (Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9)) ” &&
  “ ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (0 : Int) (Z.shiftl 1 30) (Z.shiftl 1 30)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((0 : Int) <= (Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9))) (PreH2 : ((Z.rem ((Znth (Znth z qr_data (0 : Int)) prefix_values (0 : Int)) - (Znth ((Znth z ql_data (0 : Int)) - 1) prefix_values (0 : Int))) 9) < 9)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (w <= INT_MAX)) (PreH7 : ((Znth z ql_data (0 : Int)) <= INT_MAX)) (PreH8 : ((Znth z qr_data (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth z qk_data (0 : Int)) <= INT_MAX)) (PreH10 : ((Z.shiftl 1 30) <= INT_MAX)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (w >= INT_MIN)) (PreH15 : ((Znth z ql_data (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth z qr_data (0 : Int)) >= INT_MIN)) (PreH17 : ((Znth z qk_data (0 : Int)) >= INT_MIN)) (PreH18 : ((Z.shiftl 1 30) >= INT_MIN)) (PreH19 : (z < m)) (PreH20 : (n = ((@Zlength Int) (text)))) (PreH21 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH22 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH23 : (pre ≠ (0 : Int))) (PreH24 : (2 <= ((@Zlength Int) (text)))) (PreH25 : (((@Zlength Int) (text)) <= 200000)) (PreH26 : (1 <= w)) (PreH27 : (w < ((@Zlength Int) (text)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH29 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH30 : (((@Zlength Int) (ql_data)) = m)) (PreH31 : (((@Zlength Int) (qr_data)) = m)) (PreH32 : (((@Zlength Int) (qk_data)) = m)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH34 : ((0 : Int) <= z)) (PreH35 : (z <= m)) (PreH36 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH37 : (((@Zlength Int) (position_values)) = 18)) (PreH38 : (DigitPrefixSums text prefix_values n)) (PreH39 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH40 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH41 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (0 : Int) (Z.shiftl 1 30) (Z.shiftl 1 30)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  intro state hh
  exact ⟨best_initial text w (Znth z qs __default),hh.2⟩

private noncomputable def canonical_solver_entail_wit_11_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH2 : (a < 9)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (pre ≠ (0 : Int))) (PreH7 : (2 <= ((@Zlength Int) (text)))) (PreH8 : (((@Zlength Int) (text)) <= 200000)) (PreH9 : (1 <= w)) (PreH10 : (w < ((@Zlength Int) (text)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH13 : (((@Zlength Int) (ql_data)) = m)) (PreH14 : (((@Zlength Int) (qr_data)) = m)) (PreH15 : (((@Zlength Int) (qk_data)) = m)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < m)) (PreH19 : ((0 : Int) <= a)) (PreH20 : (a <= 9)) (PreH21 : (l = (Znth z ql_data (0 : Int)))) (PreH22 : (r = (Znth z qr_data (0 : Int)))) (PreH23 : (k = (Znth z qk_data (0 : Int)))) (PreH24 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH25 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH26 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH27 : (1 <= l)) (PreH28 : (l <= r)) (PreH29 : (r <= n)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k < 9)) (PreH32 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH33 : ((0 : Int) <= v)) (PreH34 : (v < 9)) (PreH35 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH36 : (((@Zlength Int) (position_values)) = 18)) (PreH37 : (DigitPrefixSums text prefix_values n)) (PreH38 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH39 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH40 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH41 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  ((( &( "b" ) )) # Int |-> (((Z.rem (k - (a * v)) 9) + 9)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best2" ) )) # Int |-> (best2))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9)) ” &&
  “ (((Z.rem (k - (a * v)) 9) + 9) < 9) ” &&
  “ (best1 <= INT_MAX) ” &&
  “ (best2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (r <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (w <= INT_MAX) ” &&
  “ (best1 >= INT_MIN) ” &&
  “ (best2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (r >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (w >= INT_MIN) ” &&
  “ ((Z.rem (k - (a * v)) 9) < (0 : Int)) ” &&
  “ (a < 9) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix out2_prefix) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) a best1 best2) ”
  &&  ((( &( "b" ) )) # Int |-> (((Z.rem (k - (a * v)) 9) + 9)))
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best2" ) )) # Int |-> (best2))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (best1 <= INT_MAX)) (PreH2 : (best2 <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (r <= INT_MAX)) (PreH6 : (l <= INT_MAX)) (PreH7 : (a <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (w <= INT_MAX)) (PreH12 : (((Z.rem (k - (a * v)) 9) + 9) <= INT_MAX)) (PreH13 : (best1 >= INT_MIN)) (PreH14 : (best2 >= INT_MIN)) (PreH15 : (v >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (r >= INT_MIN)) (PreH18 : (l >= INT_MIN)) (PreH19 : (a >= INT_MIN)) (PreH20 : (z >= INT_MIN)) (PreH21 : (n >= INT_MIN)) (PreH22 : (m >= INT_MIN)) (PreH23 : (w >= INT_MIN)) (PreH24 : (((Z.rem (k - (a * v)) 9) + 9) >= INT_MIN)) (PreH25 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH26 : (a < 9)) (PreH27 : (n = ((@Zlength Int) (text)))) (PreH28 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH29 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH30 : (pre ≠ (0 : Int))) (PreH31 : (2 <= ((@Zlength Int) (text)))) (PreH32 : (((@Zlength Int) (text)) <= 200000)) (PreH33 : (1 <= w)) (PreH34 : (w < ((@Zlength Int) (text)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH36 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH37 : (((@Zlength Int) (ql_data)) = m)) (PreH38 : (((@Zlength Int) (qr_data)) = m)) (PreH39 : (((@Zlength Int) (qk_data)) = m)) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH41 : ((0 : Int) <= z)) (PreH42 : (z < m)) (PreH43 : ((0 : Int) <= a)) (PreH44 : (a <= 9)) (PreH45 : (l = (Znth z ql_data (0 : Int)))) (PreH46 : (r = (Znth z qr_data (0 : Int)))) (PreH47 : (k = (Znth z qk_data (0 : Int)))) (PreH48 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH49 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH50 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH51 : (1 <= l)) (PreH52 : (l <= r)) (PreH53 : (r <= n)) (PreH54 : ((0 : Int) <= k)) (PreH55 : (k < 9)) (PreH56 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH57 : ((0 : Int) <= v)) (PreH58 : (v < 9)) (PreH59 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH60 : (((@Zlength Int) (position_values)) = 18)) (PreH61 : (DigitPrefixSums text prefix_values n)) (PreH62 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH63 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH64 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH65 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_11_1 := by
  change canonical_solver_entail_wit_11_1
  unfold canonical_solver_entail_wit_11_1
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65
  have hn:=Int.emod_nonneg (k-a*v) (by omega:(9:Int)≠0)
  have hh:=Int.emod_lt_of_pos (k-a*v) (by omega:(0:Int)<9)
  have he:=rem_normalize (k-a*v)
  intro state hs
  refine ⟨?_,hs.2⟩
  change _ ≤ _
  have hh:=he.2 (by omega);omega

private noncomputable def canonical_solver_entail_wit_11_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH2 : (a < 9)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (pre ≠ (0 : Int))) (PreH7 : (2 <= ((@Zlength Int) (text)))) (PreH8 : (((@Zlength Int) (text)) <= 200000)) (PreH9 : (1 <= w)) (PreH10 : (w < ((@Zlength Int) (text)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH13 : (((@Zlength Int) (ql_data)) = m)) (PreH14 : (((@Zlength Int) (qr_data)) = m)) (PreH15 : (((@Zlength Int) (qk_data)) = m)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < m)) (PreH19 : ((0 : Int) <= a)) (PreH20 : (a <= 9)) (PreH21 : (l = (Znth z ql_data (0 : Int)))) (PreH22 : (r = (Znth z qr_data (0 : Int)))) (PreH23 : (k = (Znth z qk_data (0 : Int)))) (PreH24 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH25 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH26 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH27 : (1 <= l)) (PreH28 : (l <= r)) (PreH29 : (r <= n)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k < 9)) (PreH32 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH33 : ((0 : Int) <= v)) (PreH34 : (v < 9)) (PreH35 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH36 : (((@Zlength Int) (position_values)) = 18)) (PreH37 : (DigitPrefixSums text prefix_values n)) (PreH38 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH39 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH40 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH41 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  ((( &( "b" ) )) # Int |-> ((Z.rem (k - (a * v)) 9)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best2" ) )) # Int |-> (best2))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  “ ((0 : Int) <= (Z.rem (k - (a * v)) 9)) ” &&
  “ ((Z.rem (k - (a * v)) 9) < 9) ” &&
  “ (best1 <= INT_MAX) ” &&
  “ (best2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (r <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (a <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (w <= INT_MAX) ” &&
  “ (best1 >= INT_MIN) ” &&
  “ (best2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (r >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (a >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (w >= INT_MIN) ” &&
  “ ((Z.rem (k - (a * v)) 9) >= (0 : Int)) ” &&
  “ (a < 9) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix out2_prefix) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) a best1 best2) ”
  &&  ((( &( "b" ) )) # Int |-> ((Z.rem (k - (a * v)) 9)))
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qr" ) )) # Ptr |-> (qr))
  ** ((( &( "qk" ) )) # Ptr |-> (qk))
  ** ((( &( "out1" ) )) # Ptr |-> (out1))
  ** ((( &( "out2" ) )) # Ptr |-> (out2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best2" ) )) # Int |-> (best2))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (best1 <= INT_MAX)) (PreH2 : (best2 <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (r <= INT_MAX)) (PreH6 : (l <= INT_MAX)) (PreH7 : (a <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (w <= INT_MAX)) (PreH12 : ((Z.rem (k - (a * v)) 9) <= INT_MAX)) (PreH13 : (best1 >= INT_MIN)) (PreH14 : (best2 >= INT_MIN)) (PreH15 : (v >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (r >= INT_MIN)) (PreH18 : (l >= INT_MIN)) (PreH19 : (a >= INT_MIN)) (PreH20 : (z >= INT_MIN)) (PreH21 : (n >= INT_MIN)) (PreH22 : (m >= INT_MIN)) (PreH23 : (w >= INT_MIN)) (PreH24 : ((Z.rem (k - (a * v)) 9) >= INT_MIN)) (PreH25 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH26 : (a < 9)) (PreH27 : (n = ((@Zlength Int) (text)))) (PreH28 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH29 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH30 : (pre ≠ (0 : Int))) (PreH31 : (2 <= ((@Zlength Int) (text)))) (PreH32 : (((@Zlength Int) (text)) <= 200000)) (PreH33 : (1 <= w)) (PreH34 : (w < ((@Zlength Int) (text)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH36 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH37 : (((@Zlength Int) (ql_data)) = m)) (PreH38 : (((@Zlength Int) (qr_data)) = m)) (PreH39 : (((@Zlength Int) (qk_data)) = m)) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH41 : ((0 : Int) <= z)) (PreH42 : (z < m)) (PreH43 : ((0 : Int) <= a)) (PreH44 : (a <= 9)) (PreH45 : (l = (Znth z ql_data (0 : Int)))) (PreH46 : (r = (Znth z qr_data (0 : Int)))) (PreH47 : (k = (Znth z qk_data (0 : Int)))) (PreH48 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH49 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH50 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH51 : (1 <= l)) (PreH52 : (l <= r)) (PreH53 : (r <= n)) (PreH54 : ((0 : Int) <= k)) (PreH55 : (k < 9)) (PreH56 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH57 : ((0 : Int) <= v)) (PreH58 : (v < 9)) (PreH59 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH60 : (((@Zlength Int) (position_values)) = 18)) (PreH61 : (DigitPrefixSums text prefix_values n)) (PreH62 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH63 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH64 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH65 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ ((Z.rem (k - (a * v)) 9) < 9) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_11_2 := by
  change canonical_solver_entail_wit_11_2
  unfold canonical_solver_entail_wit_11_2
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65
  have hn:=Int.emod_nonneg (k-a*v) (by omega:(9:Int)≠0)
  have hh:=Int.emod_lt_of_pos (k-a*v) (by omega:(0:Int)<9)
  have he:=rem_normalize (k-a*v)
  intro state hs
  refine ⟨?_,hs.2⟩
  change _< _
  exact Int.tmod_lt_of_pos _ (by omega)

private noncomputable def canonical_solver_entail_wit_12_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH6 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH6 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_1 := by
  change canonical_solver_entail_wit_12_1
  unfold canonical_solver_entail_wit_12_1
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H67
  rw[H31] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H64 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H64 hp
  have hb:=H66 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H31 H65 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H52
    change r=(Znth z qs __default).1.2 at H53
    rw[←H52,←H53]
    rw[hv,←rem_nonneg _ hb.1]
    exact H60
  have hk:k=(Znth z qs __default).2:=H54
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) ha0.1 H69 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a = (Z.rem (k - (a * v)) 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH6 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a = (Z.rem (k - (a * v)) 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH6 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_2 := by
  change canonical_solver_entail_wit_12_2
  unfold canonical_solver_entail_wit_12_2
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H67
  rw[H31] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H64 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H64 hp
  have hb:=H66 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H31 H65 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H52
    change r=(Znth z qs __default).1.2 at H53
    rw[←H52,←H53]
    rw[hv,←rem_nonneg _ hb.1]
    exact H60
  have hk:k=(Znth z qs __default).2:=H54
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hab:a=(Z.rem (k-a*v) 9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) ha0.1 H69 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_3 := by
  change canonical_solver_entail_wit_12_3
  unfold canonical_solver_entail_wit_12_3
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H67
  rw[H31] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H64 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H64 hp
  have hb:=H66 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H31 H65 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H52
    change r=(Znth z qs __default).1.2 at H53
    rw[←H52,←H53]
    rw[hv,←rem_nonneg _ hb.1]
    exact H60
  have hk:k=(Znth z qs __default).2:=H54
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9+9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) ha0.1 H69 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < best1)) (PreH2 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH3 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH4 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH7 : (best1 <= INT_MAX)) (PreH8 : (best2 <= INT_MAX)) (PreH9 : (v <= INT_MAX)) (PreH10 : (k <= INT_MAX)) (PreH11 : (r <= INT_MAX)) (PreH12 : (l <= INT_MAX)) (PreH13 : (a <= INT_MAX)) (PreH14 : (z <= INT_MAX)) (PreH15 : (n <= INT_MAX)) (PreH16 : (m <= INT_MAX)) (PreH17 : (w <= INT_MAX)) (PreH18 : (best1 >= INT_MIN)) (PreH19 : (best2 >= INT_MIN)) (PreH20 : (v >= INT_MIN)) (PreH21 : (k >= INT_MIN)) (PreH22 : (r >= INT_MIN)) (PreH23 : (l >= INT_MIN)) (PreH24 : (a >= INT_MIN)) (PreH25 : (z >= INT_MIN)) (PreH26 : (n >= INT_MIN)) (PreH27 : (m >= INT_MIN)) (PreH28 : (w >= INT_MIN)) (PreH29 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH30 : (a < 9)) (PreH31 : (n = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH34 : (pre ≠ (0 : Int))) (PreH35 : (2 <= ((@Zlength Int) (text)))) (PreH36 : (((@Zlength Int) (text)) <= 200000)) (PreH37 : (1 <= w)) (PreH38 : (w < ((@Zlength Int) (text)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH40 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH41 : (((@Zlength Int) (ql_data)) = m)) (PreH42 : (((@Zlength Int) (qr_data)) = m)) (PreH43 : (((@Zlength Int) (qk_data)) = m)) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH45 : ((0 : Int) <= z)) (PreH46 : (z < m)) (PreH47 : ((0 : Int) <= a)) (PreH48 : (a <= 9)) (PreH49 : (l = (Znth z ql_data (0 : Int)))) (PreH50 : (r = (Znth z qr_data (0 : Int)))) (PreH51 : (k = (Znth z qk_data (0 : Int)))) (PreH52 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH53 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH54 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH55 : (1 <= l)) (PreH56 : (l <= r)) (PreH57 : (r <= n)) (PreH58 : ((0 : Int) <= k)) (PreH59 : (k < 9)) (PreH60 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH61 : ((0 : Int) <= v)) (PreH62 : (v < 9)) (PreH63 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH64 : (((@Zlength Int) (position_values)) = 18)) (PreH65 : (DigitPrefixSums text prefix_values n)) (PreH66 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH67 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH68 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH69 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_4 := by
  change canonical_solver_entail_wit_12_4
  unfold canonical_solver_entail_wit_12_4
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H67
  rw[H31] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H64 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H64 hp
  have hb:=H66 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H31 H65 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H52
    change r=(Znth z qs __default).1.2 at H53
    rw[←H52,←H53]
    rw[hv,←rem_nonneg _ hb.1]
    exact H60
  have hk:k=(Znth z qs __default).2:=H54
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hab:a=(Z.rem (k-a*v) 9+9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) ha0.1 H69 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 (Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_5 := by
  change canonical_solver_entail_wit_12_5
  unfold canonical_solver_entail_wit_12_5
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hab:a=(Z.rem (k-a*v) 9+9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) ha0.1 H71 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  rw[H2] at hstep
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 (Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_6 := by
  change canonical_solver_entail_wit_12_6
  unfold canonical_solver_entail_wit_12_6
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9+9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) ha0.1 H71 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  rw[H2] at hstep
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 (Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_7 := by
  change canonical_solver_entail_wit_12_7
  unfold canonical_solver_entail_wit_12_7
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hab:a=(Z.rem (k-a*v) 9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) ha0.1 H71 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  rw[H2] at hstep
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) (Znth (2 * a) position_values (0 : Int)) (Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) < best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 (Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_8 := by
  change canonical_solver_entail_wit_12_8
  unfold canonical_solver_entail_wit_12_8
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hstep:=best_take text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) ha0.1 H71 hc.1 hc.2.1 hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  rw[H2] at hstep
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_9 := by
  change canonical_solver_entail_wit_12_9
  unfold canonical_solver_entail_wit_12_9
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hab:a=(Z.rem (k-a*v) 9+9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) H71 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH8 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_10 := by
  change canonical_solver_entail_wit_12_10
  unfold canonical_solver_entail_wit_12_10
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9+9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) H71 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a = (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_11 := by
  change canonical_solver_entail_wit_12_11
  unfold canonical_solver_entail_wit_12_11
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hab:a=(Z.rem (k-a*v) 9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) H71 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= best2)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) = best1)) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH4 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH5 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH6 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH7 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH8 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH9 : (best1 <= INT_MAX)) (PreH10 : (best2 <= INT_MAX)) (PreH11 : (v <= INT_MAX)) (PreH12 : (k <= INT_MAX)) (PreH13 : (r <= INT_MAX)) (PreH14 : (l <= INT_MAX)) (PreH15 : (a <= INT_MAX)) (PreH16 : (z <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (m <= INT_MAX)) (PreH19 : (w <= INT_MAX)) (PreH20 : (best1 >= INT_MIN)) (PreH21 : (best2 >= INT_MIN)) (PreH22 : (v >= INT_MIN)) (PreH23 : (k >= INT_MIN)) (PreH24 : (r >= INT_MIN)) (PreH25 : (l >= INT_MIN)) (PreH26 : (a >= INT_MIN)) (PreH27 : (z >= INT_MIN)) (PreH28 : (n >= INT_MIN)) (PreH29 : (m >= INT_MIN)) (PreH30 : (w >= INT_MIN)) (PreH31 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH32 : (a < 9)) (PreH33 : (n = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH35 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH36 : (pre ≠ (0 : Int))) (PreH37 : (2 <= ((@Zlength Int) (text)))) (PreH38 : (((@Zlength Int) (text)) <= 200000)) (PreH39 : (1 <= w)) (PreH40 : (w < ((@Zlength Int) (text)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH42 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH43 : (((@Zlength Int) (ql_data)) = m)) (PreH44 : (((@Zlength Int) (qr_data)) = m)) (PreH45 : (((@Zlength Int) (qk_data)) = m)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH47 : ((0 : Int) <= z)) (PreH48 : (z < m)) (PreH49 : ((0 : Int) <= a)) (PreH50 : (a <= 9)) (PreH51 : (l = (Znth z ql_data (0 : Int)))) (PreH52 : (r = (Znth z qr_data (0 : Int)))) (PreH53 : (k = (Znth z qk_data (0 : Int)))) (PreH54 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH55 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH56 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH57 : (1 <= l)) (PreH58 : (l <= r)) (PreH59 : (r <= n)) (PreH60 : ((0 : Int) <= k)) (PreH61 : (k < 9)) (PreH62 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH63 : ((0 : Int) <= v)) (PreH64 : (v < 9)) (PreH65 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH66 : (((@Zlength Int) (position_values)) = 18)) (PreH67 : (DigitPrefixSums text prefix_values n)) (PreH68 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH69 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH70 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH71 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_12 := by
  change canonical_solver_entail_wit_12_12
  unfold canonical_solver_entail_wit_12_12
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H69
  rw[H33] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H66 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H66 hp
  have hb:=H68 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H33 H67 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H54
    change r=(Znth z qs __default).1.2 at H55
    rw[←H54,←H55]
    rw[hv,←rem_nonneg _ hb.1]
    exact H62
  have hk:k=(Znth z qs __default).2:=H56
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) H71 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH7 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH7 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_13 := by
  change canonical_solver_entail_wit_12_13
  unfold canonical_solver_entail_wit_12_13
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H68
  rw[H32] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H65 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H65 hp
  have hb:=H67 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H32 H66 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H53
    change r=(Znth z qs __default).1.2 at H54
    rw[←H53,←H54]
    rw[hv,←rem_nonneg _ hb.1]
    exact H61
  have hk:k=(Znth z qs __default).2:=H55
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0) H70 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a = (Z.rem (k - (a * v)) 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH7 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a = (Z.rem (k - (a * v)) 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH7 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_14 := by
  change canonical_solver_entail_wit_12_14
  unfold canonical_solver_entail_wit_12_14
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H68
  rw[H32] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H65 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H65 hp
  have hb:=H67 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H32 H66 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H53
    change r=(Znth z qs __default).1.2 at H54
    rw[←H53,←H54]
    rw[hv,←rem_nonneg _ hb.1]
    exact H61
  have hk:k=(Znth z qs __default).2:=H55
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hab:a=(Z.rem (k-a*v) 9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) H70 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH7 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH7 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_15 := by
  change canonical_solver_entail_wit_12_15
  unfold canonical_solver_entail_wit_12_15
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H68
  rw[H32] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H65 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H65 hp
  have hb:=H67 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H32 H66 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H53
    change r=(Znth z qs __default).1.2 at H54
    rw[←H53,←H54]
    rw[hv,←rem_nonneg _ hb.1]
    exact H61
  have hk:k=(Znth z qs __default).2:=H55
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hc:=candidate_other text w (Znth z qs __default) a (Z.rem (k-a*v) 9+9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) (by omega) ha.1 hslots.1 (by omega) (by omega) (by omega) he
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0) H70 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_16 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH7 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) ≠ best1)) (PreH2 : ((Znth (2 * a) position_values (0 : Int)) >= best1)) (PreH3 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) >= (0 : Int))) (PreH4 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH7 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH8 : (best1 <= INT_MAX)) (PreH9 : (best2 <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (k <= INT_MAX)) (PreH12 : (r <= INT_MAX)) (PreH13 : (l <= INT_MAX)) (PreH14 : (a <= INT_MAX)) (PreH15 : (z <= INT_MAX)) (PreH16 : (n <= INT_MAX)) (PreH17 : (m <= INT_MAX)) (PreH18 : (w <= INT_MAX)) (PreH19 : (best1 >= INT_MIN)) (PreH20 : (best2 >= INT_MIN)) (PreH21 : (v >= INT_MIN)) (PreH22 : (k >= INT_MIN)) (PreH23 : (r >= INT_MIN)) (PreH24 : (l >= INT_MIN)) (PreH25 : (a >= INT_MIN)) (PreH26 : (z >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (m >= INT_MIN)) (PreH29 : (w >= INT_MIN)) (PreH30 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH31 : (a < 9)) (PreH32 : (n = ((@Zlength Int) (text)))) (PreH33 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH34 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH35 : (pre ≠ (0 : Int))) (PreH36 : (2 <= ((@Zlength Int) (text)))) (PreH37 : (((@Zlength Int) (text)) <= 200000)) (PreH38 : (1 <= w)) (PreH39 : (w < ((@Zlength Int) (text)))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH41 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH42 : (((@Zlength Int) (ql_data)) = m)) (PreH43 : (((@Zlength Int) (qr_data)) = m)) (PreH44 : (((@Zlength Int) (qk_data)) = m)) (PreH45 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH46 : ((0 : Int) <= z)) (PreH47 : (z < m)) (PreH48 : ((0 : Int) <= a)) (PreH49 : (a <= 9)) (PreH50 : (l = (Znth z ql_data (0 : Int)))) (PreH51 : (r = (Znth z qr_data (0 : Int)))) (PreH52 : (k = (Znth z qk_data (0 : Int)))) (PreH53 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH54 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH55 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH56 : (1 <= l)) (PreH57 : (l <= r)) (PreH58 : (r <= n)) (PreH59 : ((0 : Int) <= k)) (PreH60 : (k < 9)) (PreH61 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH62 : ((0 : Int) <= v)) (PreH63 : (v < 9)) (PreH64 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH65 : (((@Zlength Int) (position_values)) = 18)) (PreH66 : (DigitPrefixSums text prefix_values n)) (PreH67 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH68 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH69 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH70 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_16 := by
  change canonical_solver_entail_wit_12_16
  unfold canonical_solver_entail_wit_12_16
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H68
  rw[H32] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H65 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H65 hp
  have hb:=H67 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H32 H66 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H53
    change r=(Znth z qs __default).1.2 at H54
    rw[←H53,←H54]
    rw[hv,←rem_nonneg _ hb.1]
    exact H61
  have hk:k=(Znth z qs __default).2:=H55
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hab:a=(Z.rem (k-a*v) 9+9):=by omega
  have hc:=candidate_same text w (Znth z qs __default) a (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) (by omega) ha.1 (by simpa only[←hab] using hslots.2) (by omega) (by omega) (hab.trans he)
  have hx:=hc.1.2.1
  change (Znth (2*a) position_values 0)+w-1 ≤ Zlength text at hx
  have hstep:=best_keep text w (Znth z qs __default) a best1 best2 (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) H70 (by omega) hc.2.2 (by unfold PairLexLe;dsimp only;omega)
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_17 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH3 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH4 : (best1 <= INT_MAX)) (PreH5 : (best2 <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (a <= INT_MAX)) (PreH11 : (z <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (w <= INT_MAX)) (PreH15 : (best1 >= INT_MIN)) (PreH16 : (best2 >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (r >= INT_MIN)) (PreH20 : (l >= INT_MIN)) (PreH21 : (a >= INT_MIN)) (PreH22 : (z >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : (m >= INT_MIN)) (PreH25 : (w >= INT_MIN)) (PreH26 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH27 : (a < 9)) (PreH28 : (n = ((@Zlength Int) (text)))) (PreH29 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH30 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH31 : (pre ≠ (0 : Int))) (PreH32 : (2 <= ((@Zlength Int) (text)))) (PreH33 : (((@Zlength Int) (text)) <= 200000)) (PreH34 : (1 <= w)) (PreH35 : (w < ((@Zlength Int) (text)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH37 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH38 : (((@Zlength Int) (ql_data)) = m)) (PreH39 : (((@Zlength Int) (qr_data)) = m)) (PreH40 : (((@Zlength Int) (qk_data)) = m)) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH42 : ((0 : Int) <= z)) (PreH43 : (z < m)) (PreH44 : ((0 : Int) <= a)) (PreH45 : (a <= 9)) (PreH46 : (l = (Znth z ql_data (0 : Int)))) (PreH47 : (r = (Znth z qr_data (0 : Int)))) (PreH48 : (k = (Znth z qk_data (0 : Int)))) (PreH49 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH50 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH51 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH52 : (1 <= l)) (PreH53 : (l <= r)) (PreH54 : (r <= n)) (PreH55 : ((0 : Int) <= k)) (PreH56 : (k < 9)) (PreH57 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH58 : ((0 : Int) <= v)) (PreH59 : (v < 9)) (PreH60 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH61 : (((@Zlength Int) (position_values)) = 18)) (PreH62 : (DigitPrefixSums text prefix_values n)) (PreH63 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH64 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH65 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH66 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH3 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH4 : (best1 <= INT_MAX)) (PreH5 : (best2 <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (a <= INT_MAX)) (PreH11 : (z <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (w <= INT_MAX)) (PreH15 : (best1 >= INT_MIN)) (PreH16 : (best2 >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (r >= INT_MIN)) (PreH20 : (l >= INT_MIN)) (PreH21 : (a >= INT_MIN)) (PreH22 : (z >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : (m >= INT_MIN)) (PreH25 : (w >= INT_MIN)) (PreH26 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH27 : (a < 9)) (PreH28 : (n = ((@Zlength Int) (text)))) (PreH29 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH30 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH31 : (pre ≠ (0 : Int))) (PreH32 : (2 <= ((@Zlength Int) (text)))) (PreH33 : (((@Zlength Int) (text)) <= 200000)) (PreH34 : (1 <= w)) (PreH35 : (w < ((@Zlength Int) (text)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH37 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH38 : (((@Zlength Int) (ql_data)) = m)) (PreH39 : (((@Zlength Int) (qr_data)) = m)) (PreH40 : (((@Zlength Int) (qk_data)) = m)) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH42 : ((0 : Int) <= z)) (PreH43 : (z < m)) (PreH44 : ((0 : Int) <= a)) (PreH45 : (a <= 9)) (PreH46 : (l = (Znth z ql_data (0 : Int)))) (PreH47 : (r = (Znth z qr_data (0 : Int)))) (PreH48 : (k = (Znth z qk_data (0 : Int)))) (PreH49 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH50 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH51 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH52 : (1 <= l)) (PreH53 : (l <= r)) (PreH54 : (r <= n)) (PreH55 : ((0 : Int) <= k)) (PreH56 : (k < 9)) (PreH57 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH58 : ((0 : Int) <= v)) (PreH59 : (v < 9)) (PreH60 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH61 : (((@Zlength Int) (position_values)) = 18)) (PreH62 : (DigitPrefixSums text prefix_values n)) (PreH63 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH64 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH65 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH66 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_17 := by
  change canonical_solver_entail_wit_12_17
  unfold canonical_solver_entail_wit_12_17
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H64
  rw[H28] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H61 hp
  have hb:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H61 hp
  have hstep:=best_skip text w (Znth z qs __default) a best1 best2 H66 (no_first_pair text w _ a _ ha.1 (by omega))
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_18 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH3 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH4 : (best1 <= INT_MAX)) (PreH5 : (best2 <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (a <= INT_MAX)) (PreH11 : (z <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (w <= INT_MAX)) (PreH15 : (best1 >= INT_MIN)) (PreH16 : (best2 >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (r >= INT_MIN)) (PreH20 : (l >= INT_MIN)) (PreH21 : (a >= INT_MIN)) (PreH22 : (z >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : (m >= INT_MIN)) (PreH25 : (w >= INT_MIN)) (PreH26 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH27 : (a < 9)) (PreH28 : (n = ((@Zlength Int) (text)))) (PreH29 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH30 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH31 : (pre ≠ (0 : Int))) (PreH32 : (2 <= ((@Zlength Int) (text)))) (PreH33 : (((@Zlength Int) (text)) <= 200000)) (PreH34 : (1 <= w)) (PreH35 : (w < ((@Zlength Int) (text)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH37 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH38 : (((@Zlength Int) (ql_data)) = m)) (PreH39 : (((@Zlength Int) (qr_data)) = m)) (PreH40 : (((@Zlength Int) (qk_data)) = m)) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH42 : ((0 : Int) <= z)) (PreH43 : (z < m)) (PreH44 : ((0 : Int) <= a)) (PreH45 : (a <= 9)) (PreH46 : (l = (Znth z ql_data (0 : Int)))) (PreH47 : (r = (Znth z qr_data (0 : Int)))) (PreH48 : (k = (Znth z qk_data (0 : Int)))) (PreH49 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH50 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH51 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH52 : (1 <= l)) (PreH53 : (l <= r)) (PreH54 : (r <= n)) (PreH55 : ((0 : Int) <= k)) (PreH56 : (k < 9)) (PreH57 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH58 : ((0 : Int) <= v)) (PreH59 : (v < 9)) (PreH60 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH61 : (((@Zlength Int) (position_values)) = 18)) (PreH62 : (DigitPrefixSums text prefix_values n)) (PreH63 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH64 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH65 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH66 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * a) position_values (0 : Int)) < (0 : Int))) (PreH2 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH3 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH4 : (best1 <= INT_MAX)) (PreH5 : (best2 <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (a <= INT_MAX)) (PreH11 : (z <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (w <= INT_MAX)) (PreH15 : (best1 >= INT_MIN)) (PreH16 : (best2 >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (r >= INT_MIN)) (PreH20 : (l >= INT_MIN)) (PreH21 : (a >= INT_MIN)) (PreH22 : (z >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : (m >= INT_MIN)) (PreH25 : (w >= INT_MIN)) (PreH26 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH27 : (a < 9)) (PreH28 : (n = ((@Zlength Int) (text)))) (PreH29 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH30 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH31 : (pre ≠ (0 : Int))) (PreH32 : (2 <= ((@Zlength Int) (text)))) (PreH33 : (((@Zlength Int) (text)) <= 200000)) (PreH34 : (1 <= w)) (PreH35 : (w < ((@Zlength Int) (text)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH37 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH38 : (((@Zlength Int) (ql_data)) = m)) (PreH39 : (((@Zlength Int) (qr_data)) = m)) (PreH40 : (((@Zlength Int) (qk_data)) = m)) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH42 : ((0 : Int) <= z)) (PreH43 : (z < m)) (PreH44 : ((0 : Int) <= a)) (PreH45 : (a <= 9)) (PreH46 : (l = (Znth z ql_data (0 : Int)))) (PreH47 : (r = (Znth z qr_data (0 : Int)))) (PreH48 : (k = (Znth z qk_data (0 : Int)))) (PreH49 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH50 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH51 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH52 : (1 <= l)) (PreH53 : (l <= r)) (PreH54 : (r <= n)) (PreH55 : ((0 : Int) <= k)) (PreH56 : (k < 9)) (PreH57 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH58 : ((0 : Int) <= v)) (PreH59 : (v < 9)) (PreH60 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH61 : (((@Zlength Int) (position_values)) = 18)) (PreH62 : (DigitPrefixSums text prefix_values n)) (PreH63 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH64 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH65 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH66 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_18 := by
  change canonical_solver_entail_wit_12_18
  unfold canonical_solver_entail_wit_12_18
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H64
  rw[H28] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H61 hp
  have hb:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H61 hp
  have hstep:=best_skip text w (Znth z qs __default) a best1 best2 H66 (no_first_pair text w _ a _ ha.1 (by omega))
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_19 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * ((Z.rem (k - (a * v)) 9) + 9)) + 1) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a = ((Z.rem (k - (a * v)) 9) + 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_19 := by
  change canonical_solver_entail_wit_12_19
  unfold canonical_solver_entail_wit_12_19
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H66
  rw[H30] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H63 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H63 hp
  have hb:=H65 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H30 H64 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H51
    change r=(Znth z qs __default).1.2 at H52
    rw[←H51,←H52]
    rw[hv,←rem_nonneg _ hb.1]
    exact H59
  have hk:k=(Znth z qs __default).2:=H53
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hab:a=(Z.rem (k-a*v) 9+9):=by omega
  have hf:=(first_present text w _ a _ ha.1 (by omega)).1
  have heq:(Znth (2*a) position_values 0)=Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0:=congrArg (fun t=>Znth (2*t) position_values 0) hab
  have hf2:WindowStart text w (Zlength text-w+1) (Z.rem (k-a*v) 9+9) (Znth (2*(Z.rem (k-a*v) 9+9)) position_values 0):=by simpa only[←hab] using hf
  have hnone:=no_distinct_second text w (Znth z qs __default) a (Z.rem (k-a*v) 9+9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9+9)+1) position_values 0) hf (by rw[heq];exact hf2) (by rw[heq];exact hslots.2) (by omega) he
  have hstep:=best_skip text w (Znth z qs __default) a best1 best2 H68 hnone
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_20 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * ((Z.rem (k - (a * v)) 9) + 9)) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a ≠ ((Z.rem (k - (a * v)) 9) + 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Z.rem (k - (a * v)) 9) + 9))) (PreH5 : (((Z.rem (k - (a * v)) 9) + 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) < (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_20 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_20 := by
  change canonical_solver_entail_wit_12_20
  unfold canonical_solver_entail_wit_12_20
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68
  have hb0:0 ≤ (Z.rem (k-a*v) 9+9) ∧ (Z.rem (k-a*v) 9+9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H66
  rw[H30] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H63 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9+9) hb0 H63 hp
  have hb:=H65 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H30 H64 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H51
    change r=(Znth z qs __default).1.2 at H52
    rw[←H51,←H52]
    rw[hv,←rem_nonneg _ hb.1]
    exact H59
  have hk:k=(Znth z qs __default).2:=H53
  have he:(Z.rem (k-a*v) 9+9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).2 (by omega)
  have hnone:=no_second_class text w (Znth z qs __default) a (Z.rem (k-a*v) 9+9) _ hslots.1 (by omega) he
  have hstep:=best_skip text w (Znth z qs __default) a best1 best2 H68 hnone
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_21 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a = (Z.rem (k - (a * v)) 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH5 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth ((2 * (Z.rem (k - (a * v)) 9)) + 1) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a = (Z.rem (k - (a * v)) 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH5 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_21 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_21 := by
  change canonical_solver_entail_wit_12_21
  unfold canonical_solver_entail_wit_12_21
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H66
  rw[H30] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H63 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H63 hp
  have hb:=H65 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H30 H64 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H51
    change r=(Znth z qs __default).1.2 at H52
    rw[←H51,←H52]
    rw[hv,←rem_nonneg _ hb.1]
    exact H59
  have hk:k=(Znth z qs __default).2:=H53
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hab:a=(Z.rem (k-a*v) 9):=by omega
  have hf:=(first_present text w _ a _ ha.1 (by omega)).1
  have heq:(Znth (2*a) position_values 0)=Znth (2*(Z.rem (k-a*v) 9)) position_values 0:=congrArg (fun t=>Znth (2*t) position_values 0) hab
  have hf2:WindowStart text w (Zlength text-w+1) (Z.rem (k-a*v) 9) (Znth (2*(Z.rem (k-a*v) 9)) position_values 0):=by simpa only[←hab] using hf
  have hnone:=no_distinct_second text w (Znth z qs __default) a (Z.rem (k-a*v) 9) (Znth (2*a) position_values 0) (Znth (2*(Z.rem (k-a*v) 9)+1) position_values 0) hf (by rw[heq];exact hf2) (by rw[heq];exact hslots.2) (by omega) he
  have hstep:=best_skip text w (Znth z qs __default) a best1 best2 H68 hnone
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_22 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH5 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ ((0 : Int) <= (a + 1)) ” &&
  “ ((a + 1) <= 9) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((Znth (2 * (Z.rem (k - (a * v)) 9)) position_values (0 : Int)) < (0 : Int))) (PreH2 : (a ≠ (Z.rem (k - (a * v)) 9))) (PreH3 : ((Znth (2 * a) position_values (0 : Int)) >= (0 : Int))) (PreH4 : ((0 : Int) <= (Z.rem (k - (a * v)) 9))) (PreH5 : ((Z.rem (k - (a * v)) 9) < 9)) (PreH6 : (best1 <= INT_MAX)) (PreH7 : (best2 <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (r <= INT_MAX)) (PreH11 : (l <= INT_MAX)) (PreH12 : (a <= INT_MAX)) (PreH13 : (z <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (m <= INT_MAX)) (PreH16 : (w <= INT_MAX)) (PreH17 : (best1 >= INT_MIN)) (PreH18 : (best2 >= INT_MIN)) (PreH19 : (v >= INT_MIN)) (PreH20 : (k >= INT_MIN)) (PreH21 : (r >= INT_MIN)) (PreH22 : (l >= INT_MIN)) (PreH23 : (a >= INT_MIN)) (PreH24 : (z >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (m >= INT_MIN)) (PreH27 : (w >= INT_MIN)) (PreH28 : ((Z.rem (k - (a * v)) 9) >= (0 : Int))) (PreH29 : (a < 9)) (PreH30 : (n = ((@Zlength Int) (text)))) (PreH31 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH32 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH33 : (pre ≠ (0 : Int))) (PreH34 : (2 <= ((@Zlength Int) (text)))) (PreH35 : (((@Zlength Int) (text)) <= 200000)) (PreH36 : (1 <= w)) (PreH37 : (w < ((@Zlength Int) (text)))) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH39 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH40 : (((@Zlength Int) (ql_data)) = m)) (PreH41 : (((@Zlength Int) (qr_data)) = m)) (PreH42 : (((@Zlength Int) (qk_data)) = m)) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH44 : ((0 : Int) <= z)) (PreH45 : (z < m)) (PreH46 : ((0 : Int) <= a)) (PreH47 : (a <= 9)) (PreH48 : (l = (Znth z ql_data (0 : Int)))) (PreH49 : (r = (Znth z qr_data (0 : Int)))) (PreH50 : (k = (Znth z qk_data (0 : Int)))) (PreH51 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH52 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH53 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH54 : (1 <= l)) (PreH55 : (l <= r)) (PreH56 : (r <= n)) (PreH57 : ((0 : Int) <= k)) (PreH58 : (k < 9)) (PreH59 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH60 : ((0 : Int) <= v)) (PreH61 : (v < 9)) (PreH62 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH63 : (((@Zlength Int) (position_values)) = 18)) (PreH64 : (DigitPrefixSums text prefix_values n)) (PreH65 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH66 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH67 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH68 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) (a + 1) best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_12_22 := by
  change canonical_solver_entail_wit_12_22
  unfold canonical_solver_entail_wit_12_22
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68
  have hb0:0 ≤ (Z.rem (k-a*v) 9) ∧ (Z.rem (k-a*v) 9)<9:=by omega
  have ha0:0 ≤ a ∧ a<9:=by omega
  have hp:= H66
  rw[H30] at hp
  have ha:=flat_slots_zero text w (Zlength text-w+1) position_values a ha0 H63 hp
  have hslots:=flat_slots_zero text w (Zlength text-w+1) position_values (Z.rem (k-a*v) 9) hb0 H63 hp
  have hb:=H65 (l-1) r (by omega)
  have hv:=decimal_prefix_mod text prefix_values n (l-1) r H30 H64 (by omega)
  have hvq:v=DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9:=by
    change l=(Znth z qs __default).1.1 at H51
    change r=(Znth z qs __default).1.2 at H52
    rw[←H51,←H52]
    rw[hv,←rem_nonneg _ hb.1]
    exact H59
  have hk:k=(Znth z qs __default).2:=H53
  have he:(Z.rem (k-a*v) 9)=((Znth z qs __default).2-a*(DecimalSub text ((Znth z qs __default).1.1-1) ((Znth z qs __default).1.2-1)%9))%9:=by
    rw[←hk,←hvq]
    exact (rem_normalize (k-a*v)).1 (by omega)
  have hnone:=no_second_class text w (Znth z qs __default) a (Z.rem (k-a*v) 9) _ hslots.1 (by omega) he
  have hstep:=best_skip text w (Znth z qs __default) a best1 best2 H68 hnone
  intro state hh
  exact ⟨hstep,hh.2⟩

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (a >= 9)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < m)) (PreH18 : ((0 : Int) <= a)) (PreH19 : (a <= 9)) (PreH20 : (l = (Znth z ql_data (0 : Int)))) (PreH21 : (r = (Znth z qr_data (0 : Int)))) (PreH22 : (k = (Znth z qk_data (0 : Int)))) (PreH23 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH24 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH25 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH26 : (1 <= l)) (PreH27 : (l <= r)) (PreH28 : (r <= n)) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k < 9)) (PreH31 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH32 : ((0 : Int) <= v)) (PreH33 : (v < 9)) (PreH34 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH35 : (((@Zlength Int) (position_values)) = 18)) (PreH36 : (DigitPrefixSums text prefix_values n)) (PreH37 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH38 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH39 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH40 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < m) ” &&
  “ (l = (Znth z ql_data (0 : Int))) ” &&
  “ (r = (Znth z qr_data (0 : Int))) ” &&
  “ (k = (Znth z qk_data (0 : Int))) ” &&
  “ (l = (ztriple_1 ((Znth z qs __default)))) ” &&
  “ (r = (ztriple_2 ((Znth z qs __default)))) ” &&
  “ (k = (ztriple_3 ((Znth z qs __default)))) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 9) ” &&
  “ (v = (Z.rem ((Znth r prefix_values_2 (0 : Int)) - (Znth (l - 1) prefix_values_2 (0 : Int))) 9)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 9) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs z out1_prefix_2 out2_prefix_2) ” &&
  “ (QueryBestPrefix text w (Znth z qs __default) 9 best1 best2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (a : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (a >= 9)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < m)) (PreH18 : ((0 : Int) <= a)) (PreH19 : (a <= 9)) (PreH20 : (l = (Znth z ql_data (0 : Int)))) (PreH21 : (r = (Znth z qr_data (0 : Int)))) (PreH22 : (k = (Znth z qk_data (0 : Int)))) (PreH23 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH24 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH25 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH26 : (1 <= l)) (PreH27 : (l <= r)) (PreH28 : (r <= n)) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k < 9)) (PreH31 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH32 : ((0 : Int) <= v)) (PreH33 : (v < 9)) (PreH34 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH35 : (((@Zlength Int) (position_values)) = 18)) (PreH36 : (DigitPrefixSums text prefix_values n)) (PreH37 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH38 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH39 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH40 : (QueryBestPrefix text w (Znth z qs __default) a best1 best2)) ,
  TT && emp 
|--
  “ (QueryBestPrefix text w (Znth z qs __default) 9 best1 best2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z a l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40
  have he:a=9:=by omega
  subst a
  intro state hh
  exact ⟨H40,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (best1 = (Z.shiftl 1 30))) (PreH2 : (best1 = (Z.shiftl 1 30))) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (pre ≠ (0 : Int))) (PreH7 : (2 <= ((@Zlength Int) (text)))) (PreH8 : (((@Zlength Int) (text)) <= 200000)) (PreH9 : (1 <= w)) (PreH10 : (w < ((@Zlength Int) (text)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH13 : (((@Zlength Int) (ql_data)) = m)) (PreH14 : (((@Zlength Int) (qr_data)) = m)) (PreH15 : (((@Zlength Int) (qk_data)) = m)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < m)) (PreH19 : (l = (Znth z ql_data (0 : Int)))) (PreH20 : (r = (Znth z qr_data (0 : Int)))) (PreH21 : (k = (Znth z qk_data (0 : Int)))) (PreH22 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH23 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH24 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH25 : (1 <= l)) (PreH26 : (l <= r)) (PreH27 : (r <= n)) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k < 9)) (PreH30 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH31 : ((0 : Int) <= v)) (PreH32 : (v < 9)) (PreH33 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH34 : (((@Zlength Int) (position_values)) = 18)) (PreH35 : (DigitPrefixSums text prefix_values n)) (PreH36 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH37 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH38 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH39 : (QueryBestPrefix text w (Znth z qs __default) 9 best1 best2)) ,
  (naive_C_Rules.IntArray.seg out2 (0 : Int) (z + 1) (out2_prefix ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out2 (z + 1) m)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) (z + 1) (out1_prefix ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out1 (z + 1) m)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= m) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs (z + 1) out1_prefix_2 out2_prefix_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) (z + 1) out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 (z + 1) m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) (z + 1) out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 (z + 1) m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (best1 = (Z.shiftl 1 30))) (PreH2 : (best1 = (Z.shiftl 1 30))) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (pre ≠ (0 : Int))) (PreH7 : (2 <= ((@Zlength Int) (text)))) (PreH8 : (((@Zlength Int) (text)) <= 200000)) (PreH9 : (1 <= w)) (PreH10 : (w < ((@Zlength Int) (text)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH13 : (((@Zlength Int) (ql_data)) = m)) (PreH14 : (((@Zlength Int) (qr_data)) = m)) (PreH15 : (((@Zlength Int) (qk_data)) = m)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < m)) (PreH19 : (l = (Znth z ql_data (0 : Int)))) (PreH20 : (r = (Znth z qr_data (0 : Int)))) (PreH21 : (k = (Znth z qk_data (0 : Int)))) (PreH22 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH23 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH24 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH25 : (1 <= l)) (PreH26 : (l <= r)) (PreH27 : (r <= n)) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k < 9)) (PreH30 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH31 : ((0 : Int) <= v)) (PreH32 : (v < 9)) (PreH33 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH34 : (((@Zlength Int) (position_values)) = 18)) (PreH35 : (DigitPrefixSums text prefix_values n)) (PreH36 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH37 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH38 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH39 : (QueryBestPrefix text w (Znth z qs __default) 9 best1 best2)) ,
  TT && emp 
|--
  “ (QueryOutputPrefix w text qs (z + 1) (out1_prefix ++ ((-1) :: (@List.nil Int))) (out2_prefix ++ ((-1) :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39
  have ha:=best_answer_none text w (Znth z qs __default) best1 best2 (by omega) (by omega) H39 (by exact H1)
  have hp:=output_step text w qs z (-1) (-1) out1_prefix out2_prefix __default (by omega) H38 ha
  intro state hh
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (best1 ≠ (Z.shiftl 1 30))) (PreH2 : (best1 ≠ (Z.shiftl 1 30))) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (pre ≠ (0 : Int))) (PreH7 : (2 <= ((@Zlength Int) (text)))) (PreH8 : (((@Zlength Int) (text)) <= 200000)) (PreH9 : (1 <= w)) (PreH10 : (w < ((@Zlength Int) (text)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH13 : (((@Zlength Int) (ql_data)) = m)) (PreH14 : (((@Zlength Int) (qr_data)) = m)) (PreH15 : (((@Zlength Int) (qk_data)) = m)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < m)) (PreH19 : (l = (Znth z ql_data (0 : Int)))) (PreH20 : (r = (Znth z qr_data (0 : Int)))) (PreH21 : (k = (Znth z qk_data (0 : Int)))) (PreH22 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH23 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH24 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH25 : (1 <= l)) (PreH26 : (l <= r)) (PreH27 : (r <= n)) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k < 9)) (PreH30 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH31 : ((0 : Int) <= v)) (PreH32 : (v < 9)) (PreH33 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH34 : (((@Zlength Int) (position_values)) = 18)) (PreH35 : (DigitPrefixSums text prefix_values n)) (PreH36 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH37 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH38 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH39 : (QueryBestPrefix text w (Znth z qs __default) 9 best1 best2)) ,
  (naive_C_Rules.IntArray.seg out2 (0 : Int) (z + 1) (out2_prefix ++ (best2 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out2 (z + 1) m)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) (z + 1) (out1_prefix ++ (best1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out1 (z + 1) m)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_prefix_2 : (List Int), EX out2_prefix_2 : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= m) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs (z + 1) out1_prefix_2 out2_prefix_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) (z + 1) out1_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out1 (z + 1) m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) (z + 1) out2_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg out2 (z + 1) m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) (l : Int) (r : Int) (k : Int) (v : Int) (best2 : Int) (best1 : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (best1 ≠ (Z.shiftl 1 30))) (PreH2 : (best1 ≠ (Z.shiftl 1 30))) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH5 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH6 : (pre ≠ (0 : Int))) (PreH7 : (2 <= ((@Zlength Int) (text)))) (PreH8 : (((@Zlength Int) (text)) <= 200000)) (PreH9 : (1 <= w)) (PreH10 : (w < ((@Zlength Int) (text)))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH12 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH13 : (((@Zlength Int) (ql_data)) = m)) (PreH14 : (((@Zlength Int) (qr_data)) = m)) (PreH15 : (((@Zlength Int) (qk_data)) = m)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < m)) (PreH19 : (l = (Znth z ql_data (0 : Int)))) (PreH20 : (r = (Znth z qr_data (0 : Int)))) (PreH21 : (k = (Znth z qk_data (0 : Int)))) (PreH22 : (l = (ztriple_1 ((Znth z qs __default))))) (PreH23 : (r = (ztriple_2 ((Znth z qs __default))))) (PreH24 : (k = (ztriple_3 ((Znth z qs __default))))) (PreH25 : (1 <= l)) (PreH26 : (l <= r)) (PreH27 : (r <= n)) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k < 9)) (PreH30 : (v = (Z.rem ((Znth r prefix_values (0 : Int)) - (Znth (l - 1) prefix_values (0 : Int))) 9))) (PreH31 : ((0 : Int) <= v)) (PreH32 : (v < 9)) (PreH33 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH34 : (((@Zlength Int) (position_values)) = 18)) (PreH35 : (DigitPrefixSums text prefix_values n)) (PreH36 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH37 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH38 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) (PreH39 : (QueryBestPrefix text w (Znth z qs __default) 9 best1 best2)) ,
  TT && emp 
|--
  “ (QueryOutputPrefix w text qs (z + 1) (out1_prefix ++ (best1 :: (@List.nil Int))) (out2_prefix ++ (best2 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z l r k v best2 best1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39
  have ha:=best_answer_found text w (Znth z qs __default) best1 best2 H39 (by exact H1)
  have hp:=output_step text w qs z best1 best2 out1_prefix out2_prefix __default (by omega) H38 ha
  intro state hh
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (z >= m)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z <= m)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH23 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.seg out1 (0 : Int) z out1_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out1 z m)
  ** (naive_C_Rules.IntArray.seg out2 (0 : Int) z out2_prefix)
  ** (naive_C_Rules.IntArray.undef_seg out2 z m)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values)
|--
  EX prefix_values_2 : (List Int), EX position_values_2 : (List Int), EX out1_data_now : (List Int), EX out2_data_now : (List Int),
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (pre ≠ (0 : Int)) ” &&
  “ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9))) ” &&
  “ (((@Zlength Int) (prefix_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (position_values_2)) = 18) ” &&
  “ (DigitPrefixSums text prefix_values_2 n) ” &&
  “ forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int)))) ∧ (((Znth hi prefix_values_2 (0 : Int)) - (Znth lo prefix_values_2 (0 : Int))) <= (9 * (hi - lo))))) ” &&
  “ (FlatPositionsPrefix text w ((n - w) + 1) position_values_2) ” &&
  “ (QueryOutputPrefix w text qs m out1_data_now out2_data_now) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.full out1 m out1_data_now)
  ** (naive_C_Rules.IntArray.full out2 m out2_data_now)
  ** (naive_C_Rules.IntArray.full pre (n + 1) prefix_values_2)
  ** (naive_C_Rules.IntArray.full ( &( "pos" ) ) 18 position_values_2)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_prefix : (List Int)) (out2_prefix : (List Int)) (n : Int) (pre : Int) (z : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (z >= m)) (PreH2 : (n = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH4 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH5 : (pre ≠ (0 : Int))) (PreH6 : (2 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : (1 <= w)) (PreH9 : (w < ((@Zlength Int) (text)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH11 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH12 : (((@Zlength Int) (ql_data)) = m)) (PreH13 : (((@Zlength Int) (qr_data)) = m)) (PreH14 : (((@Zlength Int) (qk_data)) = m)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z <= m)) (PreH18 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH19 : (((@Zlength Int) (position_values)) = 18)) (PreH20 : (DigitPrefixSums text prefix_values n)) (PreH21 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH22 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH23 : (QueryOutputPrefix w text qs z out1_prefix out2_prefix)) ,
  TT && emp 
|--
  “ (QueryOutputPrefix w text qs m out1_prefix out2_prefix) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_entail_wit_15 := by
  change canonical_solver_entail_wit_15
  unfold canonical_solver_entail_wit_15
  right
  intro text qs ql_data qr_data qk_data w m prefix_values position_values out1_prefix out2_prefix n pre z __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have he:z=m:=by omega
  subst z
  intro state hh
  exact ⟨H23,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (ql : Int) (qr : Int) (qk : Int) (out1 : Int) (out2 : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_data_now : (List Int)) (out2_data_now : (List Int)) (n : Int) (pre : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (__default_2 : (Int × Int)),
forall (PreH1 : (n = ((@Zlength Int) (text)))) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH4 : (pre ≠ (0 : Int))) (PreH5 : (2 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : (1 <= w)) (PreH8 : (w < ((@Zlength Int) (text)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH11 : (((@Zlength Int) (ql_data)) = m)) (PreH12 : (((@Zlength Int) (qr_data)) = m)) (PreH13 : (((@Zlength Int) (qk_data)) = m)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH15 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (position_values)) = 18)) (PreH17 : (DigitPrefixSums text prefix_values n)) (PreH18 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH19 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH20 : (QueryOutputPrefix w text qs m out1_data_now out2_data_now)) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.full out1 m out1_data_now)
  ** (naive_C_Rules.IntArray.full out2 m out2_data_now)
|--
  EX out : (List (Int × Int)), EX out1_data : (List Int), EX out2_data : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib.Spec  w text qs out) ” &&
  “ (((@Zlength (Int × Int)) (out)) = m) ” &&
  “ (((@Zlength Int) (out1_data)) = m) ” &&
  “ (((@Zlength Int) (out2_data)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i out1_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i out __default_2)))) ∧ ((Znth i out2_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i out __default_2)))))) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full ql m ql_data)
  ** (naive_C_Rules.IntArray.full qr m qr_data)
  ** (naive_C_Rules.IntArray.full qk m qk_data)
  ** (naive_C_Rules.IntArray.full out1 m out1_data)
  ** (naive_C_Rules.IntArray.full out2 m out2_data)
) ∨
(
forall (text : (List Int)) (qs : (List ((Int × Int) × Int))) (ql_data : (List Int)) (qr_data : (List Int)) (qk_data : (List Int)) (s : Int) (w : Int) (m : Int) (prefix_values : (List Int)) (position_values : (List Int)) (out1_data_now : (List Int)) (out2_data_now : (List Int)) (n : Int) (pre : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (__default_2 : (Int × Int)),
forall (PreH1 : (n = ((@Zlength Int) (text)))) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text)))) (PreH3 : (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int))))) (PreH4 : (pre ≠ (0 : Int))) (PreH5 : (2 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : (1 <= w)) (PreH8 : (w < ((@Zlength Int) (text)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) (PreH10 : (m = ((@Zlength ((Int × Int) × Int)) (qs)))) (PreH11 : (((@Zlength Int) (ql_data)) = m)) (PreH12 : (((@Zlength Int) (qr_data)) = m)) (PreH13 : (((@Zlength Int) (qk_data)) = m)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((((Znth j ql_data (0 : Int)) = (ztriple_1 ((Znth j qs __default)))) ∧ ((Znth j qr_data (0 : Int)) = (ztriple_2 ((Znth j qs __default))))) ∧ ((Znth j qk_data (0 : Int)) = (ztriple_3 ((Znth j qs __default))))) ∧ (1 <= (Znth j ql_data (0 : Int)))) ∧ ((Znth j ql_data (0 : Int)) <= (Znth j qr_data (0 : Int)))) ∧ ((Znth j qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth j qk_data (0 : Int)))) ∧ ((Znth j qk_data (0 : Int)) < 9)))) (PreH15 : (((@Zlength Int) (prefix_values)) = (n + 1))) (PreH16 : (((@Zlength Int) (position_values)) = 18)) (PreH17 : (DigitPrefixSums text prefix_values n)) (PreH18 : forall (lo : Int), forall (hi : Int), (((((0 : Int) <= lo) ∧ (lo <= hi)) ∧ (hi <= n)) -> (((0 : Int) <= ((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int)))) ∧ (((Znth hi prefix_values (0 : Int)) - (Znth lo prefix_values (0 : Int))) <= (9 * (hi - lo)))))) (PreH19 : (FlatPositionsPrefix text w ((n - w) + 1) position_values)) (PreH20 : (QueryOutputPrefix w text qs m out1_data_now out2_data_now)) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
|--
  EX out : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib.Spec  w text qs out) ” &&
  “ (((@Zlength (Int × Int)) (out)) = m) ” &&
  “ (((@Zlength Int) (out1_data_now)) = m) ” &&
  “ (((@Zlength Int) (out2_data_now)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i out1_data_now (0 : Int)) = ((@Prod.fst Int Int) ((Znth i out __default_2)))) ∧ ((Znth i out2_data_now (0 : Int)) = ((@Prod.snd Int Int) ((Znth i out __default_2)))))) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro text qs ql_data qr_data qk_data s w m prefix_values position_values out1_data_now out2_data_now n pre __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hp:=H20
  rw[H10] at hp
  obtain ⟨pairs,hs,hl,h1,h2,hr⟩:=output_complete text w qs out1_data_now out2_data_now __default_2 hp
  intro state hh
  exact ⟨pairs,hs,by change Zlength pairs=m;omega,by change Zlength out1_data_now=m;omega,by change Zlength out2_data_now=m;omega,fun i hi=>hr i (by change 0 ≤ i ∧ i< m at hi;omega),hh⟩

private noncomputable def canonical_solver_which_implies_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ”
  &&  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
) ∨
(
forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57)))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.c_string  (text)) = (text ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) (text))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ”
  &&  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
)

theorem proof_of_solver_which_implies_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_goal.solver_which_implies_wit_1 := by
  change canonical_solver_which_implies_wit_1
  unfold canonical_solver_which_implies_wit_1
  right
  intro text s H1 H2 H3
  have hv:SimpleC.stdlib.string_lib.valid_string text:=by
    constructor
    · intro i hi;have hc:=H3 i hi;omega
    · intro i hi;have hc:=H3 i hi;omega
  intro state hh
  exact ⟨rfl,rfl,hv,hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_proof_manual
