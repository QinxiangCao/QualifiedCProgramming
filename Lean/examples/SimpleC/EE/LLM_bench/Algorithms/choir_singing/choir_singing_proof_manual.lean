import SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

private theorem clear_choir_buffer (p n:Int) (xs:List Int) (hn:0≤n ∧ n≤100):
    naive_C_Rules.IntArray.full p n xs ** naive_C_Rules.IntArray.undef_seg p n 100
    |-- naive_C_Rules.IntArray.undef_full p 100 := by
  have forget:naive_C_Rules.IntArray.full p n xs |-- naive_C_Rules.IntArray.undef_seg p 0 n :=
    naive_C_Rules.toContext.derivable1_trans _ _ _
      (naive_C_Rules.IntArray.full_to_seg p n xs)
      (naive_C_Rules.IntArray.seg_to_undef_seg p 0 n xs)
  have merge:naive_C_Rules.IntArray.undef_seg p 0 n ** naive_C_Rules.IntArray.undef_seg p n 100
      |-- naive_C_Rules.IntArray.undef_full p 100 := by
    simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using
      (naive_C_Rules.IntArray.undef_seg_merge_to_undef_full p 0 n 100 hn)
  exact naive_C_Rules.toContext.derivable1_trans _ _ _
    (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ forget (fun _ hh=>hh)) merge

private noncomputable def canonical_choir_singing_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
)

theorem proof_of_choir_singing_safety_wit_10 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_safety_wit_10 := by
  change canonical_choir_singing_safety_wit_10
  unfold canonical_choir_singing_safety_wit_10
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  have hb:=left_bounds heights j (Znth j left_values 0) (H10.1 j (by omega))
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_choir_singing_safety_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
)

theorem proof_of_choir_singing_safety_wit_12 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_safety_wit_12 := by
  change canonical_choir_singing_safety_wit_12
  unfold canonical_choir_singing_safety_wit_12
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hb:=left_bounds heights j (Znth j left_values 0) (H11.1 j (by omega))
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_choir_singing_safety_wit_27 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
)

theorem proof_of_choir_singing_safety_wit_27 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_safety_wit_27 := by
  change canonical_choir_singing_safety_wit_27
  unfold canonical_choir_singing_safety_wit_27
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  have hb:=right_bounds heights j (Znth j right_values 0) (H11.1 j (by omega))
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_choir_singing_safety_wit_29 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
)

theorem proof_of_choir_singing_safety_wit_29 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_safety_wit_29 := by
  change canonical_choir_singing_safety_wit_29
  unfold canonical_choir_singing_safety_wit_29
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hb:=right_bounds heights j (Znth j right_values 0) (H12.1 j (by omega))
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_choir_singing_safety_wit_41 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
)

theorem proof_of_choir_singing_safety_wit_41 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_safety_wit_41 := by
  change canonical_choir_singing_safety_wit_41
  unfold canonical_choir_singing_safety_wit_41
  left
  intro heights nums numsSize left_values right_values k max_choir H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  have hl:=left_bounds heights k (Znth k left_values 0) (H9.1 k (by omega))
  have hr:=right_bounds heights k (Znth k right_values 0) (H10.1 k (by omega))
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_choir_singing_safety_wit_42 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ”
)

theorem proof_of_choir_singing_safety_wit_42 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_safety_wit_42 := by
  change canonical_choir_singing_safety_wit_42
  unfold canonical_choir_singing_safety_wit_42
  left
  intro heights nums numsSize left_values right_values k max_choir H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hl:=left_bounds heights k (Znth k left_values 0) (H10.1 k (by omega))
  have hr:=right_bounds heights k (Znth k right_values 0) (H11.1 k (by omega))
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_choir_singing_safety_wit_43 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
)

theorem proof_of_choir_singing_safety_wit_43 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_safety_wit_43 := by
  change canonical_choir_singing_safety_wit_43
  unfold canonical_choir_singing_safety_wit_43
  left
  intro heights nums numsSize left_values right_values k max_choir H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hl:=left_bounds heights k (Znth k left_values 0) (H10.1 k (by omega))
  have hr:=right_bounds heights k (Znth k right_values 0) (H11.1 k (by omega))
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_choir_singing_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  (naive_C_Rules.IntArray.undef_full ( &( "dp_right" ) ) 100)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_left" ) ) 100)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
|--
  EX left_written : (List Int), EX right_written : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) left_written) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_written) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) (0 : Int) left_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) (0 : Int) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) (0 : Int) right_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) (0 : Int) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  (naive_C_Rules.IntArray.undef_full ( &( "dp_right" ) ) 100)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_left" ) ) 100)
|--
  “ ((@Forall Int) ((@Eq Int) (1)) (@List.nil Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) (@List.nil Int)) ”
  &&  (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) (0 : Int) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) (0 : Int) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
)

theorem proof_of_choir_singing_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_1 := by
  change canonical_choir_singing_entail_wit_1
  unfold canonical_choir_singing_entail_wit_1
  left
  intro heights nums numsSize H1 H2 H3 H4 H5
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have ho:Forall (Eq (1:Int)) []:=.nil
  have hsp :
    (naive_C_Rules.IntArray.undef_full ( &( "dp_right" ) ) 100)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_left" ) ) 100)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) (0 : Int) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) (0 : Int) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    sep_apply (naive_C_Rules.IntArray.undef_full_split_to_undef_seg (&("dp_left")) numsSize 100 (by omega))
    sep_apply (naive_C_Rules.IntArray.undef_full_split_to_undef_seg (&("dp_right")) numsSize 100 (by omega))
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((0 : Int) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((@Forall Int) ((@Eq Int) (1)) (([]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((@Forall Int) ((@Eq Int) (1)) (([]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨([]:List Int),([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) (right_written ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_written_2 : (List Int), EX right_written_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) left_written_2) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_written_2) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) left_written_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) right_written_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) (1)) (right_written ++ (1 :: (@List.nil Int)))) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) (left_written ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_2 := by
  change canonical_choir_singing_entail_wit_2
  unfold canonical_choir_singing_entail_wit_2
  left
  intro heights nums numsSize left_written right_written i H1 H2 H3 H4 H5 H6 H7 H8
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hol:=ones_snoc left_written H7
  have hor:=ones_snoc right_written H8
  have hsp :
    (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) (right_written ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) ((left_written++[1])))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) ((right_written++[1])))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((i + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((@Forall Int) ((@Eq Int) (1)) ((left_written++[1]))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((@Forall Int) ((@Eq Int) (1)) ((right_written++[1]))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨(left_written++[1]),(right_written++[1]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) i numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values : (List Int), EX right_values : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values (0 : Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  TT && emp 
|--
  “ (ChoirDPLeftPrefix heights left_written (0 : Int)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_3 := by
  change canonical_choir_singing_entail_wit_3
  unfold canonical_choir_singing_entail_wit_3
  left
  intro heights nums numsSize left_written right_written i H1 H2 H3 H4 H5 H6 H7 H8
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hlextract :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) i numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength left_written = i-0 ” := by
    sep_apply (naive_C_Rules.IntArray.seg_Zlength (&("dp_left")) 0 i left_written)
    entailer!
  have hl := hlextract state hh
  change Zlength left_written = i-0 at hl
  have hie:i=numsSize:=by omega
  have hp:=left_empty heights left_written (by omega) H7
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) i numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_written))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_written))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    rw[hie]
    sep_apply (naive_C_Rules.IntArray.seg_to_full (&("dp_left")) 0 numsSize left_written)
    sep_apply (naive_C_Rules.IntArray.seg_to_full (&("dp_right")) 0 numsSize right_written)
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty]
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((0 : Int) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (ChoirDPLeftPrefix heights (left_written) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((@Forall Int) ((@Eq Int) (1)) (right_written)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_written,right_written,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((i - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((i - 1) + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_4 := by
  change canonical_choir_singing_entail_wit_4
  unfold canonical_choir_singing_entail_wit_4
  left
  intro heights nums numsSize left_values right_values i H1 H2 H3 H4 H5 H6 H7 H8
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hlextract :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength left_values = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_left")) numsSize left_values)
    entailer!
  have hl := hlextract state hh
  change Zlength left_values = numsSize at hl
  have hp:=left_initial heights left_values i (by omega) (by omega) H7
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((-1) <= (i - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((i - 1) < i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirLeftInnerProgress heights (left_values) i ((i - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((@Forall Int) ((@Eq Int) (1)) (right_values)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (j - 1)) ” &&
  “ ((j - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)) i ((j - 1) + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_5_1 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_5_1 := by
  change canonical_choir_singing_entail_wit_5_1
  unfold canonical_choir_singing_entail_wit_5_1
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hlextract :
    (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength (replace_Znth i (Znth j left_values 0+1) left_values) = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_left")) numsSize (replace_Znth i (Znth j left_values 0+1) left_values))
    entailer!
  have hl := hlextract state hh
  change Zlength (replace_Znth i (Znth j left_values 0+1) left_values) = numsSize at hl
  rw[Zlength_replace_Znth] at hl
  have hp:=left_take heights left_values i j (by omega) (by omega) (by omega) H11 (by assumption) (by omega)
  have hsp :
    (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize ((replace_Znth i (Znth j left_values 0+1) left_values)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((-1) <= (j - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((j - 1) < i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirLeftInnerProgress heights ((replace_Znth i (Znth j left_values 0+1) left_values)) i ((j - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((@Forall Int) ((@Eq Int) (1)) (right_values)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨(replace_Znth i (Znth j left_values 0+1) left_values),right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (j - 1)) ” &&
  “ ((j - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((j - 1) + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_5_2 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_5_2 := by
  change canonical_choir_singing_entail_wit_5_2
  unfold canonical_choir_singing_entail_wit_5_2
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hlextract :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength left_values = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_left")) numsSize left_values)
    entailer!
  have hl := hlextract state hh
  change Zlength left_values = numsSize at hl
  have hp:=left_skip heights left_values i j (by omega) (by omega) (by omega) H10 (Or.inl H1)
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((-1) <= (j - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((j - 1) < i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirLeftInnerProgress heights (left_values) i ((j - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((@Forall Int) ((@Eq Int) (1)) (right_values)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_5_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) <= (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (j - 1)) ” &&
  “ ((j - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) <= (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((j - 1) + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_5_3 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_5_3 := by
  change canonical_choir_singing_entail_wit_5_3
  unfold canonical_choir_singing_entail_wit_5_3
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hlextract :
    (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength left_values = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_left")) numsSize left_values)
    entailer!
  have hl := hlextract state hh
  change Zlength left_values = numsSize at hl
  have hp:=left_skip heights left_values i j (by omega) (by omega) (by omega) H11 (Or.inr H1)
  have hsp :
    (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((-1) <= (j - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((j - 1) < i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirLeftInnerProgress heights (left_values) i ((j - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((@Forall Int) ((@Eq Int) (1)) (right_values)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 (i + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirDPLeftPrefix heights left_values (i + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_6 := by
  change canonical_choir_singing_entail_wit_6
  unfold canonical_choir_singing_entail_wit_6
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have he:j+1=0:=by omega
  have hp:=left_complete heights left_values i (by omega) (by simpa only[he] using H9)
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((i + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (ChoirDPLeftPrefix heights (left_values) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((@Forall Int) ((@Eq Int) (1)) (right_values)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= ((numsSize - 1) + 1)) ” &&
  “ (((numsSize - 1) + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 ((numsSize - 1) + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirDPRightSuffix heights right_values ((numsSize - 1) + 1)) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_7 := by
  change canonical_choir_singing_entail_wit_7
  unfold canonical_choir_singing_entail_wit_7
  left
  intro heights nums numsSize left_values right_values i H1 H2 H3 H4 H5 H6 H7 H8
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hrextract :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength right_values = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_right")) numsSize right_values)
    entailer!
  have hr := hrextract state hh
  change Zlength right_values = numsSize at hr
  have hie:i=numsSize:=by omega
  have hpl:ChoirDPLeftPrefix heights left_values numsSize:=by simpa only[hie] using H7
  have hpr:ChoirDPRightSuffix heights right_values numsSize:=by simpa only[H4] using right_empty heights right_values (by omega) H8
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= ((numsSize - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((numsSize - 1) + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (ChoirDPRightSuffix heights (right_values) ((numsSize - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (i + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_8 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_8 := by
  change canonical_choir_singing_entail_wit_8
  unfold canonical_choir_singing_entail_wit_8
  left
  intro heights nums numsSize left_values right_values i H1 H2 H3 H4 H5 H6 H7 H8
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hrextract :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength right_values = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_right")) numsSize right_values)
    entailer!
  have hr := hrextract state hh
  change Zlength right_values = numsSize at hr
  have hp:=right_initial heights right_values i (by omega) (by omega) H8
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((i + 1) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((i + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (ChoirRightInnerProgress heights (right_values) i (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_9_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)) i (j + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_9_1 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_9_1 := by
  change canonical_choir_singing_entail_wit_9_1
  unfold canonical_choir_singing_entail_wit_9_1
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hrextract :
    (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength (replace_Znth i (Znth j right_values 0+1) right_values) = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_right")) numsSize (replace_Znth i (Znth j right_values 0+1) right_values))
    entailer!
  have hr := hrextract state hh
  change Zlength (replace_Znth i (Znth j right_values 0+1) right_values) = numsSize at hr
  rw[Zlength_replace_Znth] at hr
  have hp:=right_take heights right_values i j (by omega) (by omega) (by omega) H12 (by assumption) (by omega)
  have hsp :
    (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)))
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize ((replace_Znth i (Znth j right_values 0+1) right_values)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((i + 1) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((j + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (ChoirRightInnerProgress heights ((replace_Znth i (Znth j right_values 0+1) right_values)) i (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,(replace_Znth i (Znth j right_values 0+1) right_values),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_9_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (j + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_9_2 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_9_2 := by
  change canonical_choir_singing_entail_wit_9_2
  unfold canonical_choir_singing_entail_wit_9_2
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hrextract :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength right_values = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_right")) numsSize right_values)
    entailer!
  have hr := hrextract state hh
  change Zlength right_values = numsSize at hr
  have hp:=right_skip heights right_values i j (by omega) (by omega) (by omega) H11 (Or.inl H1)
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((i + 1) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((j + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (ChoirRightInnerProgress heights (right_values) i (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_9_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) <= (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) <= (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (j + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_9_3 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_9_3 := by
  change canonical_choir_singing_entail_wit_9_3
  unfold canonical_choir_singing_entail_wit_9_3
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hrextract :
    (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- “ Zlength right_values = numsSize ” := by
    sep_apply (naive_C_Rules.IntArray.full_Zlength (&("dp_right")) numsSize right_values)
    entailer!
  have hr := hrextract state hh
  change Zlength right_values = numsSize at hr
  have hp:=right_skip heights right_values i j (by omega) (by omega) (by omega) H12 (Or.inr H1)
  have hsp :
    (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((i + 1) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((j + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (ChoirRightInnerProgress heights (right_values) i (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= ((i - 1) + 1)) ” &&
  “ (((i - 1) + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 ((i - 1) + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirDPRightSuffix heights right_values ((i - 1) + 1)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_10 := by
  change canonical_choir_singing_entail_wit_10
  unfold canonical_choir_singing_entail_wit_10
  left
  intro heights nums numsSize left_values right_values i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have he:j=Zlength heights:=by omega
  have hp:=right_complete heights right_values i (by omega) (by simpa only[he] using H10)
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= ((i - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((i - 1) + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (ChoirDPRightSuffix heights (right_values) ((i - 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 (0 : Int)) ” &&
  “ (ChoirBestPrefix heights (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  TT && emp 
|--
  “ (ChoirBestPrefix heights (0 : Int) (0 : Int)) ” &&
  “ (ChoirDPRightSuffix heights right_values (0 : Int)) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_11 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_11 := by
  change canonical_choir_singing_entail_wit_11
  unfold canonical_choir_singing_entail_wit_11
  left
  intro heights nums numsSize left_values right_values i H1 H2 H3 H4 H5 H6 H7 H8
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have he:i+1=0:=by omega
  have hr:ChoirDPRightSuffix heights right_values 0:=by simpa only[he] using H8
  have hb:ChoirBestPrefix heights 0 0:=Or.inl ⟨rfl,rfl⟩
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((0 : Int) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((0 : Int) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (ChoirDPRightSuffix heights (right_values) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (ChoirBestPrefix heights (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_12_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= numsSize) ” &&
  “ ((0 : Int) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ” &&
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 (0 : Int)) ” &&
  “ (ChoirBestPrefix heights (k + 1) (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  TT && emp 
|--
  “ (ChoirBestPrefix heights (k + 1) (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ” &&
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= numsSize) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_12_1 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_12_1 := by
  change canonical_choir_singing_entail_wit_12_1
  unfold canonical_choir_singing_entail_wit_12_1
  left
  intro heights nums numsSize left_values right_values k max_choir H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hpeak:ChoirPeakLength heights k (Znth k left_values 0+Znth k right_values 0-1):=⟨_,_,H10.1 k (by omega),H11.1 k (by omega),rfl⟩
  have hb:=peak_bounds heights k _ hpeak
  have hp:=best_step heights k max_choir _ (by omega) H12 hpeak
  rw[max_eq_right (by omega)] at hp
  have hsp :
    (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((k + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((0 : Int) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (ChoirDPRightSuffix heights (right_values) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (ChoirBestPrefix heights (k + 1) (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_12_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= numsSize) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 (0 : Int)) ” &&
  “ (ChoirBestPrefix heights (k + 1) max_choir) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  TT && emp 
|--
  “ (ChoirBestPrefix heights (k + 1) max_choir) ”
  &&  emp
)

theorem proof_of_choir_singing_entail_wit_12_2 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_12_2 := by
  change canonical_choir_singing_entail_wit_12_2
  unfold canonical_choir_singing_entail_wit_12_2
  left
  intro heights nums numsSize left_values right_values k max_choir H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hpeak:ChoirPeakLength heights k (Znth k left_values 0+Znth k right_values 0-1):=⟨_,_,H10.1 k (by omega),H11.1 k (by omega),rfl⟩
  have hb:=peak_bounds heights k _ hpeak
  have hp:=best_step heights k max_choir _ (by omega) H12 hpeak
  rw[max_eq_left (by omega)] at hp
  have hsp :
    (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize (left_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize (right_values))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) (heights)) = numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((0 : Int) <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((k + 1) <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((0 : Int) <= max_choir) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (max_choir <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (ChoirDPLeftPrefix heights (left_values) numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (ChoirDPRightSuffix heights (right_values) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (ChoirBestPrefix heights (k + 1) max_choir) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨left_values,right_values,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hsp state hh⟩

private noncomputable def canonical_choir_singing_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirMinimumRemovals heights (numsSize - max_choir)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_left" ) ) 100)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_right" ) ) 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (ChoirMinimumRemovals heights (numsSize - max_choir)) ”
  &&  (naive_C_Rules.IntArray.undef_full ( &( "dp_left" ) ) 100)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_right" ) ) 100)
)

theorem proof_of_choir_singing_entail_wit_13 : SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal.choir_singing_entail_wit_13 := by
  change canonical_choir_singing_entail_wit_13
  unfold canonical_choir_singing_entail_wit_13
  left
  intro heights nums numsSize left_values right_values k max_choir H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have he:k=Zlength heights:=by omega
  have hp:ChoirMinimumRemovals heights (numsSize-max_choir):=by
    rw[←H4]
    exact minimum_removals heights left_values right_values max_choir (by omega) (by simpa only[H4] using H9) H10 (by simpa only[he] using H11)
  have hsp :
    (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (naive_C_Rules.IntArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
    |-- (naive_C_Rules.IntArray.full nums numsSize heights)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_left" ) ) 100)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp_right" ) ) 100) := by
    try simp only[Int.sub_zero]
    refine naive_C_Rules.toContext.derivable1_trans _
      ((naive_C_Rules.IntArray.full nums numsSize heights **
        (naive_C_Rules.IntArray.full (&("dp_left")) numsSize left_values ** naive_C_Rules.IntArray.undef_seg (&("dp_left")) numsSize 100)) **
        (naive_C_Rules.IntArray.full (&("dp_right")) numsSize right_values ** naive_C_Rules.IntArray.undef_seg (&("dp_right")) numsSize 100)) _ ?_ ?_
    · cancel
    · exact naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
        (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ hs=>hs)
          (clear_choir_buffer (&("dp_left")) numsSize left_values (by omega)))
        (clear_choir_buffer (&("dp_right")) numsSize right_values (by omega))
  have hp0 : (1 <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (numsSize <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : ((0 : Int) <= max_choir) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (max_choir <= numsSize) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (ChoirMinimumRemovals heights (numsSize - max_choir)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp state hh⟩

end SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_proof_manual
