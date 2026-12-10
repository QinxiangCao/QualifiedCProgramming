theory IntArray2D_proof_lib imports IntArray2D_goal begin

lemma positive_row_cost_bounds__matrix_bounds:
  fixes s c :: int
  assumes S: "0 < s" and C: "1 \<le> c"
  shows "1 \<le> zquot (s - 1) c + 1 \<and> zquot (s - 1) c + 1 \<le> s"
proof -
  have N: "0 \<le> s - 1" using S by linarith
  have CP: "0 < c" using C by linarith
  have Q: "zquot (s - 1) c = (s - 1) div c"
    by (rule Coqlib.zquot_pos_pos[OF N CP])
  have L: "0 \<le> (s - 1) div c"
    using N CP by (simp add: pos_imp_zdiv_nonneg_iff)
  have U: "(s - 1) div c \<le> s - 1"
  proof (cases "s - 1 = 0")
    case True then show ?thesis by simp
  next
    case False
    have "0 < s - 1" using N False by linarith
    then show ?thesis by (rule int_div_le_self)
  qed
  show ?thesis using L U Q by linarith
qed

(* Original complete propositions and proofs retained after split retirement. *)
context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: IntArray2D_goal.IntArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma legacy_max_fill_array2_entail_wit_1_split_goal_1__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) default__List_Z.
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
  by fastforce


lemma legacy_max_fill_array2_entail_wit_1_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) default__List_Z.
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
  by fastforce


lemma legacy_max_fill_array2_entail_wit_2_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) default__List_Z.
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
      (\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))))"
  by fastforce


lemma legacy_max_fill_array2_entail_wit_2_split_goal_3__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (i::int) default__List_Z.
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
      (\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))))"
  by fastforce


lemma legacy_max_fill_array2_entail_wit_4_1_split_goal_3__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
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
      (\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))))"
  by (intro allI; intro impI; assumption)


lemma legacy_max_fill_array2_entail_wit_4_1_split_goal_4__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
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
      (\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))))"
  by (intro allI; intro impI; assumption)


lemma legacy_max_fill_array2_entail_wit_4_2_split_goal_2__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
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
      (\<forall> r_2::int. (\<forall> c::int. (((((0 <= r_2) & (r_2 < grid_rows_pre)) & (0 <= c)) & (c < grid_cols_pre)) \<longrightarrow> ((0 <= (Znth c (Znth r_2 rows default__List_Z) 0)) & ((Znth c (Znth r_2 rows default__List_Z) 0) <= 1)))))))"
  by (intro allI; intro impI; assumption)


lemma legacy_max_fill_array2_entail_wit_4_2_split_goal_3__named_migration: "(\<forall> (rows::((int list) list)) (grid_rows_pre::int) (grid_cols_pre::int) (capacity_pre::int) (out::int) (sum::int) (i::int) (j::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (j >= grid_cols_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols_pre) \<longrightarrow>
      (0 <= grid_rows_pre) \<longrightarrow>
      (grid_rows_pre <= 100) \<longrightarrow>
      (0 <= grid_cols_pre) \<longrightarrow>
      (grid_cols_pre <= 100) \<longrightarrow>
      (1 <= capacity_pre) \<longrightarrow>
      (capacity_pre <= 10) \<longrightarrow>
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
      (\<forall> r::int. (((0 <= r) & (r < grid_rows_pre)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols_pre)))))"
  by (intro allI; intro impI; assumption)


lemma legacy_max_fill_array2_entail_wit_1__named_migration: "(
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
      ((  (IntArray2.full grid_pre grid_rows_pre grid_cols_pre rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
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
  &&  (IntArray2.full grid_pre grid_rows_pre grid_cols_pre rows)))))) \<or>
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
  subgoal premises H for rows n cols capacity d
  proof -
    note C = legacy_max_fill_array2_entail_wit_1_split_goal_1__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=capacity], THEN spec[where x=d]]
    note L = legacy_max_fill_array2_entail_wit_1_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=capacity], THEN spec[where x=d]]
    have cells: "\<forall>r c. ((0 \<le> r \<and> r < n) \<and> 0 \<le> c) \<and> c < cols \<longrightarrow>
      0 \<le> Znth c (Znth r rows d) 0 \<and> Znth c (Znth r rows d) 0 \<le> 1"
      by (rule C[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9)])
    have lengths: "\<forall>r. 0 \<le> r \<and> r < n \<longrightarrow> Zlength (Znth r rows d) = cols"
      by (rule L[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9)])
    show ?thesis
      using cells lengths unfolding DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done


(* Covered by the current generated auto proof; retained for migration history.
lemma current_max_fill_array2_entail_wit_1__named_migration:
  "vc.max_fill_array2_entail_wit_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by auto
*)

end

end
