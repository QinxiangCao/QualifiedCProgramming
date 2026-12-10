theory IntPtrArray2D_proof_manual
  imports IntPtrArray2D_goal IntPtrArray2D_proof_auto "Strategy_int_ptr_array2.int_ptr_array2_strategy_proof"

  IntPtrArray2D_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: IntPtrArray2D_goal.IntPtrArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

(* Restore the same concrete layout operation used to parse the generated goal. *)
abbreviation sizeof_front_end_type :: "front_end_type \<Rightarrow> int" where
  "sizeof_front_end_type \<equiv> c_layout_operations_Internal.sizeof_front_end_type
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type CArch.Arch32.ptr_size"

lemma proof_of_max_fill_safety_wit_7_split_goal_1: "vc.max_fill_safety_wit_7_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap rowptr j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using B H(7) H(12) H(23) H(1) by (auto; linarith)
  qed
  done

lemma proof_of_max_fill_safety_wit_7_split_goal_2: "vc.max_fill_safety_wit_7_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap rowptr j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using B H(7) H(12) H(23) H(1) by (auto; linarith)
  qed
  done

lemma proof_of_max_fill_safety_wit_9_split_goal_1: "vc.max_fill_safety_wit_9_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have I: "i \<le> 100" using H(3,9) by linarith
  have M: "i * cols \<le> 100 * cols" by (rule mult_right_mono[OF I H(4)])
  have B: "out + (zquot (s - 1) cap + 1) \<le> INT_MAX" using H(1-13) Q M by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_max_fill_safety_wit_9_split_goal_2: "vc.max_fill_safety_wit_9_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have B: "INT_MIN \<le> out + (zquot (s - 1) cap + 1)" using H(1-13) Q by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_max_fill_safety_wit_10_split_goal_1: "vc.max_fill_safety_wit_10_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have B: "zquot (s - 1) cap + 1 \<le> INT_MAX" using H(1-13) Q by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_max_fill_safety_wit_10_split_goal_2: "vc.max_fill_safety_wit_10_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have B: "INT_MIN \<le> zquot (s - 1) cap + 1" using H(1-13) Q by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_1_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) default__List_Z.
      ((0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> i_2::int. (\<forall> j::int. (((((0 <= i_2) & (i_2 < grid_rows_pre)) & (0 <= j)) & (j < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth j (Znth i_2 rows default__List_Z) 0)) & ((Znth j (Znth i_2 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))))"
  by blast

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_1_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) default__List_Z.
      ((0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> i_2::int. (\<forall> j::int. (((((0 <= i_2) & (i_2 < grid_rows_pre)) & (0 <= j)) & (j < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth j (Znth i_2 rows default__List_Z) 0)) & ((Znth j (Znth i_2 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))))"
  by blast

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_2_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) (row_ptr_2::int) default__List_Z.
      ((i < grid_rows_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntArray.full row_ptr_2 (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))) |-- (  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre)\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for rows n cols capacity out i ptr d m
  proof -
    have D: "Znth i rows d = Znth i rows []"
      by (rule Znth_indep[OF H(2)]) (use H(1) H(10) in simp)
    have L: "Zlength (Znth i rows d)=cols" using H(11) H(1,2) by blast
    show ?thesis using L D by simp
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_2_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) (row_ptr_2::int) default__List_Z.
      ((i < grid_rows_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntArray.full row_ptr_2 (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_2_split_goal_3__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) (row_ptr_2::int) default__List_Z.
      ((i < grid_rows_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntArray.full row_ptr_2 (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))) |-- (  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_2_split_goal_spatial__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) (row_ptr_2::int) default__List_Z.
      ((i < grid_rows_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntArray.full row_ptr_2 (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))) |-- (  (IntArray.full row_ptr_2 (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))"
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for rows n cols capacity out i ptr d m
  proof -
    have D: "Znth i rows d = Znth i rows []"
      by (rule Znth_indep[OF H(2)]) (use H(1) H(10) in simp)
    show ?thesis using H(15) by (simp only: D)
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_3_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))))"
  by blast

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_3_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))))"
  by blast

lemma proof_of_max_fill_entail_wit_4_split_goal_1: "vc.max_fill_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

lemma proof_of_max_fill_entail_wit_4_split_goal_2: "vc.max_fill_entail_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

lemma proof_of_max_fill_entail_wit_4_split_goal_3: "vc.max_fill_entail_wit_4_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

lemma proof_of_max_fill_entail_wit_4_split_goal_4: "vc.max_fill_entail_wit_4_split_goal_4"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_5_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (row_ptr::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid_pre grid_rows_pre i row_ptr rows)
  ** ((grid_pre + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_5_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (row_ptr::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid_pre grid_rows_pre i row_ptr rows)
  ** ((grid_pre + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)

lemma proof_of_max_fill_entail_wit_5_split_goal_spatial: "vc.max_fill_entail_wit_5_split_goal_spatial"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for rows grid n cols capacity ptr j i total out d m
  proof -
    note M = rules.IntPtrArray2.missing_i_merge_to_full[of i n grid ptr "Znth i rows []" rows, OF H(10,11)]
    show ?thesis
      using M rotate_sep__pointer_grid[OF PR] H(26)
      unfolding DerivedNamesSig.derivable1_def
      by (fastforce simp: replace_Znth_Znth StorePtrAsElement_Internal.storeA_def
        DerivedPred_Operations_Internal.poly_store_def
        c_layout_operations_Internal.sizeof_front_end_type_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done
qed

lemma proof_of_max_fill_entail_wit_6_1_split_goal_1: "vc.max_fill_entail_wit_6_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  show ?thesis using H(1-13) Q by (simp add: algebra_simps; linarith)
  qed
  done

lemma proof_of_max_fill_entail_wit_6_1_split_goal_2: "vc.max_fill_entail_wit_6_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  show ?thesis using H(1-13) Q by (simp add: algebra_simps; linarith)
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_6_1_split_goal_3__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))))"
  by blast

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_6_1_split_goal_4__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))))"
  by blast

lemma proof_of_max_fill_entail_wit_6_2_split_goal_1: "vc.max_fill_entail_wit_6_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows n cols cap i s out d
  proof -
  show ?thesis using H(1-13)  by (simp add: algebra_simps; linarith)
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_6_2_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))))"
  by blast

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_6_2_split_goal_3__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))))"
  by blast

lemma proof_of_max_fill_entail_wit_2_split_goal_1: "vc.max_fill_entail_wit_2_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for rows grid n cols capacity i out ptr d m
  proof -
    have D: "Znth i rows d = Znth i rows []"
      by (rule Znth_indep[OF H(2)]) (use H(1) H(10) in simp)
    have L: "Zlength (Znth i rows d) = cols" using H(11) H(1,2) by blast
    show ?thesis using L D by simp
  qed
  done

lemma proof_of_max_fill_entail_wit_2_split_goal_spatial: "vc.max_fill_entail_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols capacity i out ptr d
  proof -
    have D: "Znth i rows d = Znth i rows []"
      by (rule Znth_indep[OF H(2)]) (use H(1) H(10) in simp)
    show ?thesis
      unfolding D DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
      by (blast intro: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_max_fill_safety_wit_7 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap ptr j i s out d
  proof -
    note S1 = proof_of_max_fill_safety_wit_7_split_goal_1[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S2 = proof_of_max_fill_safety_wit_7_split_goal_2[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_safety_wit_9 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_9"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_safety_wit_9_split_goal_1[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = proof_of_max_fill_safety_wit_9_split_goal_2[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_safety_wit_10 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_10"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_safety_wit_10_split_goal_1[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = proof_of_max_fill_safety_wit_10_split_goal_2[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_1__named_migration: "(
(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) default__List_Z.
      ((0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> i_2::int. (\<forall> j::int. (((((0 <= i_2) & (i_2 < grid_rows_pre)) & (0 <= j)) & (j < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth j (Znth i_2 rows default__List_Z) 0)) & ((Znth j (Znth i_2 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid_pre grid_rows_pre rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity_pre)\<rceil>\<^sub>p &&
  \<lceil>(capacity_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (0 * grid_cols_pre))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid_pre grid_rows_pre rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) default__List_Z.
      ((0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> i_2::int. (\<forall> j::int. (((((0 <= i_2) & (i_2 < grid_rows_pre)) & (0 <= j)) & (j < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth j (Znth i_2 rows default__List_Z) 0)) & ((Znth j (Znth i_2 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap d
  proof -
    note S1 = legacy_max_fill_entail_wit_1_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)]]
    note S2 = legacy_max_fill_entail_wit_1_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_2__named_migration: "(
(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) default__List_Z.
      ((i < grid_rows_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntPtrArray2.full grid_pre grid_rows_pre rows)) |-- (  EX row_ptr::int.
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity_pre)\<rceil>\<^sub>p &&
  \<lceil>(capacity_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols_pre))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols_pre))\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid_pre grid_rows_pre i row_ptr rows)
  ** ((grid_pre + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) (row_ptr_2::int) default__List_Z.
      ((i < grid_rows_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntArray.full row_ptr_2 (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))) |-- (  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p
  &&  (IntArray.full row_ptr_2 (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list))))))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap out i ptr d
  proof -
    note S1 = legacy_max_fill_entail_wit_2_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=out], THEN spec[where x=i], THEN spec[where x=ptr], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S2 = legacy_max_fill_entail_wit_2_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=out], THEN spec[where x=i], THEN spec[where x=ptr], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S3 = legacy_max_fill_entail_wit_2_split_goal_3__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=out], THEN spec[where x=i], THEN spec[where x=ptr], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S4 = legacy_max_fill_entail_wit_2_split_goal_spatial__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=out], THEN spec[where x=i], THEN spec[where x=ptr], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    show ?thesis using S1 S2 S3 S4
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_entail_wit_2 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap i out ptr d
    using proof_of_max_fill_entail_wit_2_split_goal_1[rule_format (no_asm), OF H]
      proof_of_max_fill_entail_wit_2_split_goal_spatial[rule_format (no_asm), OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_3__named_migration: "(
(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (row_ptr_2::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid_pre grid_rows_pre i row_ptr_2 rows)
  ** ((grid_pre + (i * sizeof(PTR))) # PTR |-> row_ptr_2)
  ** (IntArray.full row_ptr_2 (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  EX row_ptr::int.
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity_pre)\<rceil>\<^sub>p &&
  \<lceil>(capacity_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols_pre))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols_pre))\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid_pre grid_rows_pre i row_ptr rows)
  ** ((grid_pre + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap i s out d
  proof -
    note S1 = legacy_max_fill_entail_wit_3_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    note S2 = legacy_max_fill_entail_wit_3_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_entail_wit_4 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    note S1 = proof_of_max_fill_entail_wit_4_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S2 = proof_of_max_fill_entail_wit_4_split_goal_2[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S3 = proof_of_max_fill_entail_wit_4_split_goal_3[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S4 = proof_of_max_fill_entail_wit_4_split_goal_4[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    show ?thesis using S1 S2 S3 S4
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_5__named_migration: "(
(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (row_ptr::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid_pre grid_rows_pre i row_ptr rows)
  ** ((grid_pre + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity_pre)\<rceil>\<^sub>p &&
  \<lceil>(capacity_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols_pre))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid_pre grid_rows_pre rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (row_ptr::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid_pre grid_rows_pre i row_ptr rows)
  ** ((grid_pre + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid_pre grid_rows_pre rows))))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap ptr out s i j d
  proof -
    note S1 = legacy_max_fill_entail_wit_5_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=out], THEN spec[where x=s], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S2 = legacy_max_fill_entail_wit_5_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=out], THEN spec[where x=s], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S3 = proof_of_max_fill_entail_wit_5_split_goal_spatial[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_entail_wit_5 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap ptr j i s out d
  proof -
    note S1 = legacy_max_fill_entail_wit_5_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=out], THEN spec[where x=s], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S2 = legacy_max_fill_entail_wit_5_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=out], THEN spec[where x=s], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S3 = proof_of_max_fill_entail_wit_5_split_goal_spatial[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_6_1__named_migration: "(
(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid_pre grid_rows_pre rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity_pre)\<rceil>\<^sub>p &&
  \<lceil>(capacity_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (out + (((sum - 1) \<div> capacity_pre) + 1)))\<rceil>\<^sub>p &&
  \<lceil>((out + (((sum - 1) \<div> capacity_pre) + 1)) <= ((i + 1) * grid_cols_pre))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid_pre grid_rows_pre rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity_pre) + 1)) <= ((i + 1) * grid_cols_pre))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (out + (((sum - 1) \<div> capacity_pre) + 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_entail_wit_6_1_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = proof_of_max_fill_entail_wit_6_1_split_goal_2[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S3 = legacy_max_fill_entail_wit_6_1_split_goal_3__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S4 = legacy_max_fill_entail_wit_6_1_split_goal_4__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2 S3 S4
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_entail_wit_6_1 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_6_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_entail_wit_6_1_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = proof_of_max_fill_entail_wit_6_1_split_goal_2[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S3 = legacy_max_fill_entail_wit_6_1_split_goal_3__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S4 = legacy_max_fill_entail_wit_6_1_split_goal_4__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2 S3 S4
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_max_fill_entail_wit_6_2__named_migration: "(
(\<forall> (rows::((int list) list)) (grid_pre::int) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid_pre grid_rows_pre rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols_pre)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols_pre <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity_pre)\<rceil>\<^sub>p &&
  \<lceil>(capacity_pre <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= ((i + 1) * grid_cols_pre))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid_pre grid_rows_pre rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows_pre) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols_pre) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols_pre)) \<longrightarrow>
      ((Zlength rows) = grid_rows_pre) \<longrightarrow>
      (\<forall> r_3::int. (((0 <= r_3) & (r_3 < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r_3 rows default__List_Z)) = grid_cols_pre))) \<longrightarrow>
      (\<forall> r_4::int. (\<forall> c_2::int. (((((0 <= r_4) & (r_4 < grid_rows_pre)) & (0 <= c_2)) & (c_2 < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c_2 (Znth r_4 rows default__List_Z) 0)) & ((Znth c_2 (Znth r_4 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(out <= ((i + 1) * grid_cols_pre))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_entail_wit_6_2_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = legacy_max_fill_entail_wit_6_2_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S3 = legacy_max_fill_entail_wit_6_2_split_goal_3__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
lemma proof_of_max_fill_entail_wit_6_2 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_6_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_entail_wit_6_2_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = legacy_max_fill_entail_wit_6_2_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S3 = legacy_max_fill_entail_wit_6_2_split_goal_3__named_migration[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
(* Covered by the current generated auto proof; retained for migration history.
lemma current_max_fill_entail_wit_1__named_migration: "vc.max_fill_entail_wit_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by auto
*)

(* Covered by the current generated auto proof; retained for migration history.
lemma current_max_fill_entail_wit_3__named_migration: "vc.max_fill_entail_wit_3"
  apply (intro allI)
  subgoal for rows grid nr nc cap ptr i s out d
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto intro!: exI[where x=ptr])
  done
*)


end

end
