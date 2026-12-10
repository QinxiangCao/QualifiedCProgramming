theory CharPtrArray2D_proof_manual
  imports CharPtrArray2D_goal CharPtrArray2D_proof_auto "Strategy_ptr_array2.ptr_array2_strategy_proof"

  CharPtrArray2D_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: CharPtrArray2D_goal.CharPtrArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

(* Restore the same concrete layout operation used to parse the generated goal. *)
abbreviation sizeof_front_end_type :: "front_end_type \<Rightarrow> int" where
  "sizeof_front_end_type \<equiv> c_layout_operations_Internal.sizeof_front_end_type
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type CArch.Arch32.ptr_size"

lemma proof_of_check_dict_case_safety_wit_39_split_goal_1: "vc.check_dict_case_safety_wit_39_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(18) H(13) H(14)])
    have bound: "i + 1 \<le> INT_MAX" using row H(12) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_check_dict_case_safety_wit_39_split_goal_2: "vc.check_dict_case_safety_wit_39_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have bound: "INT_MIN \<le> i + 1" using H(11) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_check_dict_case_safety_wit_41_split_goal_1: "vc.check_dict_case_safety_wit_41_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(16) H(11) H(12)])
    have bound: "i + 1 \<le> INT_MAX" using row H(10) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_check_dict_case_safety_wit_41_split_goal_2: "vc.check_dict_case_safety_wit_41_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have bound: "INT_MIN \<le> i + 1" using H(9) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_1_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int).
      ((dict_size_pre ~= 0) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_2::int. (\<forall> i_2::int. (((((0 <= k_2) & (k_2 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth k_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth k_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))))"
  by (intro allI; intro impI; assumption)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_1_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int).
      ((dict_size_pre ~= 0) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_2::int. (\<forall> i_2::int. (((((0 <= k_2) & (k_2 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth k_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth k_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))))"
  by (intro allI; intro impI; assumption)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_2_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (isupper::int) (islower::int) (k::int) (row_ptr_2::int) default__List_Z.
      ((k < dict_size_pre) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr_2 (Zlength (Znth k rows default__List_Z)) (Znth k rows default__List_Z))) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_2_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (isupper::int) (islower::int) (k::int) (row_ptr_2::int) default__List_Z.
      ((k < dict_size_pre) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr_2 (Zlength (Znth k rows default__List_Z)) (Znth k rows default__List_Z))) |-- (  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

lemma proof_of_check_dict_case_entail_wit_2_split_goal_spatial: "vc.check_dict_case_entail_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows n k lower upper row d
  proof -
    have E: "Znth k rows d = Znth k rows []"
      by (rule row_default_same__row_resources[OF H(6) H(2) H(1)])
    show ?thesis unfolding E DerivedNamesSig.derivable1_def by simp
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_3_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))))"
  by (intro allI; intro impI; assumption)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_3_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))))"
  by (intro allI; intro impI; assumption)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_4_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> i0::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))))"
  by (intro allI; intro impI; assumption)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_4_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))))"
  by (intro allI; intro impI; assumption)

lemma proof_of_check_dict_case_entail_wit_4_split_goal_1: "vc.check_dict_case_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(6) H(1) H(2)])
    show ?thesis using row by simp
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_1: "vc.check_dict_case_entail_wit_5_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(18) H(13) H(14)])
    have last: "Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      using row by simp
    show ?thesis by (rule nonzero_step__loop_bounds[OF H(11) H(12) last H(10)])
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_1: "vc.check_dict_case_entail_wit_5_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(16) H(11) H(12)])
    have last: "Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      using row by simp
    show ?thesis by (rule nonzero_step__loop_bounds[OF H(9) H(10) last H(8)])
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_6_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (isupper::int) (islower::int) (row_ptr::int) (k::int) (i::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0_2)) & (i0_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i0::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_6_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (isupper::int) (islower::int) (row_ptr::int) (k::int) (i::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0_2)) & (i0_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

lemma proof_of_check_dict_case_entail_wit_6_split_goal_spatial: "vc.check_dict_case_entail_wit_6_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(5,8) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(4,5)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.storeA_def
        DerivedPred_Operations_Internal.poly_store_def
        c_layout_operations_Internal.sizeof_front_end_type_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_7_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))))"
  by (intro allI; intro impI; assumption)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_7_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))))"
  by (intro allI; intro impI; assumption)

lemma proof_of_check_dict_case_return_wit_2_split_goal_spatial: "vc.check_dict_case_return_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(14,17) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(13,14)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.storeA_def
        DerivedPred_Operations_Internal.poly_store_def
        c_layout_operations_Internal.sizeof_front_end_type_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_3_split_goal_spatial: "vc.check_dict_case_return_wit_3_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(12,15) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(11,12)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.storeA_def
        DerivedPred_Operations_Internal.poly_store_def
        c_layout_operations_Internal.sizeof_front_end_type_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_4_split_goal_spatial: "vc.check_dict_case_return_wit_4_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(8,11) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(7,8)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.storeA_def
        DerivedPred_Operations_Internal.poly_store_def
        c_layout_operations_Internal.sizeof_front_end_type_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_5_split_goal_spatial: "vc.check_dict_case_return_wit_5_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(6,9) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(5,6)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.storeA_def
        DerivedPred_Operations_Internal.poly_store_def
        c_layout_operations_Internal.sizeof_front_end_type_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_6_split_goal_spatial: "vc.check_dict_case_return_wit_6_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(9,12) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(8,9)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.storeA_def
        DerivedPred_Operations_Internal.poly_store_def
        c_layout_operations_Internal.sizeof_front_end_type_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_safety_wit_39 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_39"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_safety_wit_39_split_goal_1[THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)]]
    note S2 = proof_of_check_dict_case_safety_wit_39_split_goal_2[THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_safety_wit_41 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_41"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_safety_wit_41_split_goal_1[THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    note S2 = proof_of_check_dict_case_safety_wit_41_split_goal_2[THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_1__named_migration: "(
(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int).
      ((dict_size_pre ~= 0) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_2::int. (\<forall> i_2::int. (((((0 <= k_2) & (k_2 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth k_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth k_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys_pre dict_size_pre rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(dict_size_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys_pre dict_size_pre rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size_pre::int).
      ((dict_size_pre ~= 0) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_2::int. (\<forall> i_2::int. (((((0 <= k_2) & (k_2 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth k_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth k_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre
  proof -
    note S1 = legacy_check_dict_case_entail_wit_1_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)]]
    note S2 = legacy_check_dict_case_entail_wit_1_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_2__named_migration: "(
(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (isupper::int) (islower::int) (k::int).
      ((k < dict_size_pre) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.full keys_pre dict_size_pre rows)) |-- (  EX row_ptr::int.
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(dict_size_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size_pre::int) (isupper::int) (islower::int) (k::int) (row_ptr_2::int) default__List_Z.
      ((k < dict_size_pre) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr_2 (Zlength (Znth k rows default__List_Z)) (Znth k rows default__List_Z))) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p
  &&  (CharArray.full row_ptr_2 (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list))))))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows n upper lower k row d
  proof -
    note S1 = legacy_check_dict_case_entail_wit_2_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=k], THEN spec[where x=row], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)]]
    note S2 = legacy_check_dict_case_entail_wit_2_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=k], THEN spec[where x=row], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)]]
    note S3 = proof_of_check_dict_case_entail_wit_2_split_goal_spatial[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=k], THEN spec[where x=lower], THEN spec[where x=upper], THEN spec[where x=row], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows n k lower upper row d
  proof -
    note S1 = legacy_check_dict_case_entail_wit_2_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=k], THEN spec[where x=row], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)]]
    note S2 = legacy_check_dict_case_entail_wit_2_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=k], THEN spec[where x=row], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)]]
    note S3 = proof_of_check_dict_case_entail_wit_2_split_goal_spatial[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=k], THEN spec[where x=lower], THEN spec[where x=upper], THEN spec[where x=row], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_3__named_migration: "(
(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(dict_size_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i_2)) & (i_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    note S1 = legacy_check_dict_case_entail_wit_3_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S2 = legacy_check_dict_case_entail_wit_3_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_4__named_migration: "(
(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(dict_size_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> i0::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i0::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    note S1 = legacy_check_dict_case_entail_wit_4_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S2 = legacy_check_dict_case_entail_wit_4_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S3 = proof_of_check_dict_case_entail_wit_4_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_4 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    note S1 = legacy_check_dict_case_entail_wit_4_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S2 = legacy_check_dict_case_entail_wit_4_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S3 = proof_of_check_dict_case_entail_wit_4_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_1 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_entail_wit_5_1_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)]]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_5_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_entail_wit_5_2_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_6__named_migration: "(
(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (isupper::int) (islower::int) (row_ptr::int) (k::int) (i::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0_2)) & (i0_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(dict_size_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> i0::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys_pre dict_size_pre rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (isupper::int) (islower::int) (row_ptr::int) (k::int) (i::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0_2::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0_2)) & (i0_2 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_2 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
  ** ((keys_pre + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i0::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys_pre dict_size_pre rows))))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows p n upper lower r k i
  proof -
    note S1 = legacy_check_dict_case_entail_wit_6_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=r], THEN spec[where x=k], THEN spec[where x=i], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S2 = legacy_check_dict_case_entail_wit_6_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=r], THEN spec[where x=k], THEN spec[where x=i], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S3 = proof_of_check_dict_case_entail_wit_6_split_goal_spatial[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=r], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=lower], THEN spec[where x=upper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_6 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    note S1 = legacy_check_dict_case_entail_wit_6_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=r], THEN spec[where x=k], THEN spec[where x=i], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S2 = legacy_check_dict_case_entail_wit_6_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=upper], THEN spec[where x=lower], THEN spec[where x=r], THEN spec[where x=k], THEN spec[where x=i], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S3 = proof_of_check_dict_case_entail_wit_6_split_goal_spatial[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=r], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=lower], THEN spec[where x=upper],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_check_dict_case_entail_wit_7__named_migration: "(
(\<forall> (rows::((int list) list)) (keys_pre::int) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys_pre dict_size_pre rows)) |-- (  \<lceil>(0 <= (k + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(dict_size_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys_pre dict_size_pre rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size_pre::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size_pre) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size_pre) \<longrightarrow>
      (dict_size_pre <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r_3 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_3 rows ([] :: int list) :: (int list))) - 1) (Znth r_3 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> i0::int. (((((0 <= r_4) & (r_4 < dict_size_pre)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_4 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_4 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> i::int. (((((0 <= r_2) & (r_2 < dict_size_pre)) & (0 <= i)) & (i < ((Zlength (Znth r_2 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_2 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size_pre)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    note S1 = legacy_check_dict_case_entail_wit_7_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S2 = legacy_check_dict_case_entail_wit_7_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_return_wit_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_2"
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_2_split_goal_spatial)

lemma proof_of_check_dict_case_return_wit_3 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_3"
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_3_split_goal_spatial)

lemma proof_of_check_dict_case_return_wit_4 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_4"
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_4_split_goal_spatial)

lemma proof_of_check_dict_case_return_wit_5 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_5"
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_5_split_goal_spatial)

lemma proof_of_check_dict_case_return_wit_6 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_6"
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_6_split_goal_spatial)
(* Covered by the current generated auto proof; retained for migration history.
lemma current_check_dict_case_entail_wit_1__named_migration: "vc.check_dict_case_entail_wit_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by auto
*)

(* Covered by the current generated auto proof; retained for migration history.
lemma current_check_dict_case_entail_wit_3__named_migration: "vc.check_dict_case_entail_wit_3"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by auto
*)

(* Covered by the current generated auto proof; retained for migration history.
lemma current_check_dict_case_entail_wit_7__named_migration: "vc.check_dict_case_entail_wit_7"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by auto
*)


end

end
