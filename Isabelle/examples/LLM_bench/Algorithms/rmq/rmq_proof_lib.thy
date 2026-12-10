theory rmq_proof_lib imports rmq_goal begin

lemma Znth_update_other__build:
  fixes p q :: int
  assumes "0 \<le> p" "0 \<le> q" "p \<noteq> q"
  shows "Znth p (replace_Znth q v xs) d = Znth p xs d"
  using assms unfolding Positional.Znth_def Positional.replace_Znth_def Positional.replace_nth_def
  by (auto simp: nth_list_update)

lemma lower_levels_update__build:
  assumes B: "STBuiltBeforeLevel l st K n j"
    and I: "0 \<le> i" and J: "1 \<le> j" and K: "j < K"
  shows "STBuiltBeforeLevel l (replace_Znth (i*K+j) v st) K n j"
proof (unfold STBuiltBeforeLevel_def, intro allI impI)
  fix row col :: int
  assume H: "0 \<le> row \<and> 0 \<le> col \<and> col < j \<and> row + Power2 col \<le> n"
  have KP: "0 < K" using J K by linarith
  have P: "0 \<le> row*K+col" using H KP by (simp add: mult_nonneg_nonneg)
  have Q: "0 \<le> i*K+j" using I J KP by (simp add: mult_nonneg_nonneg)
  have D: "row*K+col \<noteq> i*K+j"
    by (rule cell_index_diff_col_neq; use H J K KP in linarith)
  have C: "STCellRangeMax l st K row col"
    using B H unfolding STBuiltBeforeLevel_def by blast
  show "STCellRangeMax l (replace_Znth (i*K+j) v st) K row col"
    using C Znth_update_other__build[OF P Q D, of v st 0]
    unfolding STCellRangeMax_def by simp
qed

lemma right_level_step__build:
  assumes J: "1 \<le> j" and JK: "j < K"
    and HALF: "half = Power2 (j-1)" and LEN: "len = Power2 j"
    and I: "0 \<le> i" and N: "i+len \<le> n"
    and A: "a = Znth (i*K+j-1) st 0"
    and B: "b = Znth ((i+half)*K+j-1) st 0"
    and AB: "a < b"
    and BUILT: "STBuiltBeforeLevel l st K n j"
    and PREFIX: "STLevelPrefix l st K n j i"
  shows "STLevelPrefix l (replace_Znth (i*K+j) b st) K n j (i+1)"
proof -
  have KP: "0 < K" using J JK by linarith
  have HP: "0 < Power2 (j-1)" by (rule Power2_pos; use J in linarith)
  have DOUBLE: "Power2 j = Power2 (j-1)+Power2 (j-1)" by (rule Power2_sub1_double[OF J])
  have B1: "0 \<le> i \<and> 0 \<le> j-1 \<and> j-1 < j \<and> i+Power2 (j-1) \<le> n"
    using I J N LEN HP DOUBLE by linarith
  have B2: "0 \<le> i+half \<and> 0 \<le> j-1 \<and> j-1 < j \<and> i+half+Power2 (j-1) \<le> n"
    using I J N LEN HALF HP DOUBLE by linarith
  have C1: "STCellRangeMax l st K i (j-1)"
    using spec[OF spec[OF BUILT[unfolded STBuiltBeforeLevel_def], of i], of "j-1"] B1 by blast
  have C2: "STCellRangeMax l st K (i+half) (j-1)"
    using spec[OF spec[OF BUILT[unfolded STBuiltBeforeLevel_def], of "i+half"], of "j-1"] B2 by blast
  have Q: "0 \<le> i*K+j" using I J KP by (simp add: mult_nonneg_nonneg)
  show ?thesis
  proof (cases "i*K+j < Zlength st")
    case True
    have IDX: "0 \<le> i*K+j \<and> i*K+j < Zlength st" using Q True by simp
    show ?thesis
      by (rule STLevelPrefix_extend_by_right_max[OF J JK HALF IDX _ _ AB PREFIX C1 C2]; use A B in \<open>simp add: algebra_simps\<close>)
  next
    case False
    have H1: "1 \<le> half" using HALF HP by linarith
    have M: "K \<le> half*K" using mult_right_mono[OF H1, of K] KP by simp
    have RB0: "Zlength st \<le> i*K+j" using False by linarith
    have SM: "1 \<le> half*K" using M KP by linarith
    have E: "(i+half)*K+j-1 = (i*K+j)+(half*K-1)" by (simp add: algebra_simps)
    have RB: "Zlength st \<le> (i+half)*K+j-1" unfolding E using RB0 SM by linarith
    have B0: "b=0" using B RB Q M J JK
      unfolding Positional.Znth_def by (auto simp: algebra_simps)
    have NB: "length st \<le> nat (i*K+j)" using Q False by simp
    have UPDATE: "replace_Znth (i*K+j) b st = st"
      unfolding Positional.replace_Znth_def Positional.replace_nth_def
      by (rule list_update_beyond[OF NB])
    have RANGE: "RangeMaxValue l i (i+Power2 j) b"
      by (rule RangeMaxValue_join_right[OF J HALF AB]; use C1 C2 A B in \<open>simp add: STCellRangeMax_def algebra_simps\<close>)
    have NEW: "STCellRangeMax l st K i j"
      using RANGE B0 Q False unfolding STCellRangeMax_def Positional.Znth_def by auto
    show ?thesis unfolding UPDATE STLevelPrefix_def
    proof (intro allI impI)
      fix row :: int
      assume R: "0 \<le> row \<and> row < i+1 \<and> row+Power2 j \<le> n"
      show "STCellRangeMax l st K row j"
      proof (cases "row=i")
        case True then show ?thesis using NEW by simp
      next
        case False
        have "row < i" using R False by linarith
        then show ?thesis using PREFIX R unfolding STLevelPrefix_def by blast
      qed
    qed
  qed
qed

lemma row_column_bounds__build:
  fixes r n K c :: int
  assumes R: "0 \<le> r" "r < n" and K: "0 < K" and C: "0 \<le> c" "c < K"
  shows "0 \<le> r*K+c \<and> r*K+c < n*K"
proof -
  have P: "0 \<le> r*K" by (rule mult_nonneg_nonneg; use R K in linarith)
  have N: "(r+1)*K \<le> n*K"
    by (rule mult_right_mono; use R K in linarith)
  show ?thesis using P N C by (simp add: algebra_simps; linarith)
qed

lemma row_column_bounds__query:
  fixes r n K c :: int
  assumes "0 \<le> r" "r < n" "0 < K" "0 \<le> c" "c < K"
  shows "0 \<le> r*K+c \<and> r*K+c < n*K"
proof -
  have N: "0 \<le> r*K" using assms by (intro mult_nonneg_nonneg) auto
  have B: "(r+1)*K \<le> n*K"
    by (rule mult_right_mono) (use assms in linarith)+
  show ?thesis using assms N B by (simp add: algebra_simps; linarith)
qed
end
