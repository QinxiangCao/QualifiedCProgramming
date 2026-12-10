theory P004_2008B_square_or_not_proof_manual
  imports P004_2008B_square_or_not_goal P004_2008B_square_or_not_proof_auto

  P004_2008B_square_or_not_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P004_2008B_square_or_not_goal.P004_2008B_square_or_not_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma legacy_solver_entail_wit_1_split_goal_1__retired:
  "(\<forall> (bits::(int list)) (n_pre::int).
      ((2 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      ((Zlength bits) = n_pre) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> (((Znth i bits 0) = 48) | ((Znth i bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))))"
  by blast

lemma proof_of_solver_entail_wit_3_split_goal_1: "vc.solver_entail_wit_3_split_goal_1"
  by auto

lemma legacy_solver_entail_wit_3_split_goal_2__retired:
  "(\<forall> (bits::(int list)) (n_pre::int) (r::int).
      (((r * r) = n_pre) \<longrightarrow>
      (((r + 1) * (r + 1)) > n_pre) \<longrightarrow>
      (2 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      ((Zlength bits) = n_pre) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < n_pre)) \<longrightarrow> (((Znth k_2 bits 0) = 48) | ((Znth k_2 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n_pre) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))))"
  by blast

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  by auto

lemma legacy_solver_entail_wit_4_split_goal_2__retired:
  "(\<forall> (bits::(int list)) (n_pre::int) (i::int) (r::int).
      ((i < r) \<longrightarrow>
      (2 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      ((Zlength bits) = n_pre) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < n_pre)) \<longrightarrow> (((Znth k_2 bits 0) = 48) | ((Znth k_2 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x_2::int. (\<forall> y_3::int. (((((0 <= x_2) & (x_2 < i)) & (0 <= y_3)) & (y_3 < r)) \<longrightarrow> ((((((x_2 = 0) | (x_2 = (r - 1))) | (y_3 = 0)) | (y_3 = (r - 1))) & ((Znth ((x_2 * r) + y_3) bits 0) = 49)) | (((((x_2 ~= 0) & (x_2 ~= (r - 1))) & (y_3 ~= 0)) & (y_3 ~= (r - 1))) & ((Znth ((x_2 * r) + y_3) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48))))))))"
  by blast

lemma legacy_solver_entail_wit_4_split_goal_3__retired:
  "(\<forall> (bits::(int list)) (n_pre::int) (i::int) (r::int).
      ((i < r) \<longrightarrow>
      (2 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      ((Zlength bits) = n_pre) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < n_pre)) \<longrightarrow> (((Znth k_2 bits 0) = 48) | ((Znth k_2 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x_2::int. (\<forall> y_3::int. (((((0 <= x_2) & (x_2 < i)) & (0 <= y_3)) & (y_3 < r)) \<longrightarrow> ((((((x_2 = 0) | (x_2 = (r - 1))) | (y_3 = 0)) | (y_3 = (r - 1))) & ((Znth ((x_2 * r) + y_3) bits 0) = 49)) | (((((x_2 ~= 0) & (x_2 ~= (r - 1))) & (y_3 ~= 0)) & (y_3 ~= (r - 1))) & ((Znth ((x_2 * r) + y_3) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))))"
  by blast

lemma proof_of_solver_entail_wit_5_1_split_goal_1: "vc.solver_entail_wit_5_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_5_3_split_goal_1: "vc.solver_entail_wit_5_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_5_4_split_goal_1: "vc.solver_entail_wit_5_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_5_5_split_goal_1: "vc.solver_entail_wit_5_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_6_split_goal_1: "vc.solver_entail_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j x y
  proof -
    have jr: "j = r" using H(1,13) by linarith
    show ?thesis
    proof (cases "x < i")
      case True
      then show ?thesis using H(14,16) by blast
    next
      case False
      have xi: "x = i" using False H(16) by linarith
      show ?thesis using H(15,16) jr xi by blast
    qed
  qed
  done

lemma legacy_solver_entail_wit_6_split_goal_2__retired:
  "(\<forall> (bits::(int list)) (n_pre::int) (j::int) (i::int) (r::int).
      ((j >= r) \<longrightarrow>
      (2 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      ((Zlength bits) = n_pre) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < n_pre)) \<longrightarrow> (((Znth k_2 bits 0) = 48) | ((Znth k_2 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_2::int. (\<forall> y_2::int. (((((0 <= x_2) & (x_2 < i)) & (0 <= y_2)) & (y_2 < r)) \<longrightarrow> ((((((x_2 = 0) | (x_2 = (r - 1))) | (y_2 = 0)) | (y_2 = (r - 1))) & ((Znth ((x_2 * r) + y_2) bits 0) = 49)) | (((((x_2 ~= 0) & (x_2 ~= (r - 1))) & (y_2 ~= 0)) & (y_2 ~= (r - 1))) & ((Znth ((x_2 * r) + y_2) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_3::int. (((0 <= y_3) & (y_3 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_3 = 0)) | (y_3 = (r - 1))) & ((Znth ((i * r) + y_3) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_3 ~= 0)) & (y_3 ~= (r - 1))) & ((Znth ((i * r) + y_3) bits 0) = 48))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))))"
  by blast

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix bits n_pre r i
  assume h: "r \<le> i" "2 \<le> n_pre" "n_pre \<le> 200000"
    "Zlength bits = n_pre"
    "\<forall>k. 0 \<le> k \<and> k < n_pre \<longrightarrow> Znth k bits 0 = 48 \<or> Znth k bits 0 = 49"
    "Pre bits" "1 \<le> r" "r \<le> 447" "r*r = n_pre" "0 \<le> i" "i \<le> r"
    "\<forall>x y. (((0 \<le> x \<and> x < i) \<and> 0 \<le> y) \<and> y < r) \<longrightarrow>
      ((((x = 0 \<or> x = r-1) \<or> y = 0) \<or> y = r-1) \<and> Znth (x*r+y) bits 0 = 49) \<or>
      ((((x \<noteq> 0 \<and> x \<noteq> r-1) \<and> y \<noteq> 0) \<and> y \<noteq> r-1) \<and> Znth (x*r+y) bits 0 = 48)"
  have ir: "i = r" using h(1,11) by linarith
  have "BeautifulFlat r r bits"
    unfolding BeautifulFlat_def OnBorder_def
    using h(4,7,9,12) ir by auto
  then show "Spec bits 1" unfolding Spec_def by blast
qed

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_4_split_goal_1: "vc.solver_return_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_5_split_goal_1: "vc.solver_return_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_6_split_goal_1: "vc.solver_return_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_7_split_goal_1: "vc.solver_return_wit_7_split_goal_1"
  proof (intro allI impI)
  fix bits n_pre r
  assume h: "r*r \<noteq> n_pre" "n_pre < (r+1)*(r+1)" "2 \<le> n_pre" "n_pre \<le> 200000"
    "Zlength bits = n_pre"
    "\<forall>k. 0 \<le> k \<and> k < n_pre \<longrightarrow> Znth k bits 0 = 48 \<or> Znth k bits 0 = 49"
    "Pre bits" "0 \<le> r" "r \<le> 447" "r*r \<le> n_pre"
  have lower: "r*r < n_pre" using h(1,10) by linarith
  have "\<not> (\<exists>q. BeautifulFlat q q bits)"
  proof
    assume "\<exists>q. BeautifulFlat q q bits"
    then obtain q where q: "BeautifulFlat q q bits" by blast
    have qnonneg: "0 \<le> q" and qsq: "q*q = n_pre"
      using q h(5) unfolding BeautifulFlat_def by auto
    show False using no_square_between__square_results[OF h(8) lower h(2) qnonneg qsq] .
  qed
  then show "Spec bits 0" unfolding Spec_def by simp
qed

lemma legacy_solver_entail_wit_1__retired:
  "(
(\<forall> (bits::(int list)) (s_pre::int) (n_pre::int).
      ((2 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      ((Zlength bits) = n_pre) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> (((Znth i bits 0) = 48) | ((Znth i bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      ((  (CharArray.full s_pre n_pre bits)) |-- (  \<lceil>(2 <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 447)\<rceil>\<^sub>p &&
  \<lceil>((0 * 0) <= n_pre)\<rceil>\<^sub>p
  &&  (CharArray.full s_pre n_pre bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n_pre::int).
      ((2 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      ((Zlength bits) = n_pre) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> (((Znth i bits 0) = 48) | ((Znth i bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using legacy_solver_entail_wit_1_split_goal_1__retired[rule_format (no_asm), OF H]
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def; blast)
  done

(* Covered by the current generated auto proof; retained for migration history.
lemma proof_of_solver_entail_wit_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_1"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def; linarith)
*)

lemma proof_of_solver_entail_wit_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_3_split_goal_1[rule_format (no_asm), OF H]
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def; blast)
  done

lemma proof_of_solver_entail_wit_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_4_split_goal_1[rule_format (no_asm), OF H]
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def; blast)
  done

lemma proof_of_solver_entail_wit_5_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "i * r + 0 < r * r"
      using proof_of_solver_entail_wit_5_1_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by blast
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_5_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "(r - 1) * r + j < r * r"
      using proof_of_solver_entail_wit_5_3_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by blast
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_5_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "i * r + (r - 1) < r * r"
      using proof_of_solver_entail_wit_5_4_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by blast
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_5_5 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "i * r + j < r * r"
      using proof_of_solver_entail_wit_5_5_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by blast
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_6 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_6_split_goal_1[rule_format (no_asm), OF H]
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def; blast)
  done

lemma proof_of_solver_entail_wit_7_1_split_goal_1: "vc.solver_entail_wit_7_1_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for bits n r i j
  proof -
    let ?P = "\<lambda>y::int. (((i = 0 \<or> i = r - 1) \<or> y = 0) \<or> y = r - 1) \<and> Znth (i*r+y) bits 0 = 49 \<or> (((i \<noteq> 0 \<and> i \<noteq> r - 1) \<and> y \<noteq> 0) \<and> y \<noteq> r - 1) \<and> Znth (i*r+y) bits 0 = 48"
    have old: "\<forall>y. 0 \<le> y \<and> y < j \<longrightarrow> ?P y" using H by blast
    have cell: "?P j" using H by auto
    show ?thesis by (rule prefix_step__square_migration[OF old cell])
  qed
  done

lemma proof_of_solver_entail_wit_7_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    note S = proof_of_solver_entail_wit_7_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_7_2_split_goal_1: "vc.solver_entail_wit_7_2_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for bits n r i j
  proof -
    let ?P = "\<lambda>y::int. (((i = 0 \<or> i = r - 1) \<or> y = 0) \<or> y = r - 1) \<and> Znth (i*r+y) bits 0 = 49 \<or> (((i \<noteq> 0 \<and> i \<noteq> r - 1) \<and> y \<noteq> 0) \<and> y \<noteq> r - 1) \<and> Znth (i*r+y) bits 0 = 48"
    have old: "\<forall>y. 0 \<le> y \<and> y < j \<longrightarrow> ?P y" using H by blast
    have cell: "?P j" using H by auto
    show ?thesis by (rule prefix_step__square_migration[OF old cell])
  qed
  done

lemma proof_of_solver_entail_wit_7_2 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    note S = proof_of_solver_entail_wit_7_2_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_7_3_split_goal_1: "vc.solver_entail_wit_7_3_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for bits n r i j
  proof -
    let ?P = "\<lambda>y::int. (((i = 0 \<or> i = r - 1) \<or> y = 0) \<or> y = r - 1) \<and> Znth (i*r+y) bits 0 = 49 \<or> (((i \<noteq> 0 \<and> i \<noteq> r - 1) \<and> y \<noteq> 0) \<and> y \<noteq> r - 1) \<and> Znth (i*r+y) bits 0 = 48"
    have old: "\<forall>y. 0 \<le> y \<and> y < j \<longrightarrow> ?P y" using H by blast
    have cell: "?P j" using H by auto
    show ?thesis by (rule prefix_step__square_migration[OF old cell])
  qed
  done

lemma proof_of_solver_entail_wit_7_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    note S = proof_of_solver_entail_wit_7_3_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_7_4_split_goal_1: "vc.solver_entail_wit_7_4_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for bits n r i j
  proof -
    let ?P = "\<lambda>y::int. (((i = 0 \<or> i = r - 1) \<or> y = 0) \<or> y = r - 1) \<and> Znth (i*r+y) bits 0 = 49 \<or> (((i \<noteq> 0 \<and> i \<noteq> r - 1) \<and> y \<noteq> 0) \<and> y \<noteq> r - 1) \<and> Znth (i*r+y) bits 0 = 48"
    have old: "\<forall>y. 0 \<le> y \<and> y < j \<longrightarrow> ?P y" using H by blast
    have cell: "?P j" using H by auto
    show ?thesis by (rule prefix_step__square_migration[OF old cell])
  qed
  done

lemma proof_of_solver_entail_wit_7_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    note S = proof_of_solver_entail_wit_7_4_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bits n_pre r i
  proof -
    have S: "Spec bits 1"
      using proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm), OF h] .
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_2_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_3_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_4_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_5 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_5_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_6 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_6_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_7 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bits n_pre r
  proof -
    have S: "Spec bits 0"
      using proof_of_solver_return_wit_7_split_goal_1[rule_format (no_asm), OF h] .
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done



end

end
