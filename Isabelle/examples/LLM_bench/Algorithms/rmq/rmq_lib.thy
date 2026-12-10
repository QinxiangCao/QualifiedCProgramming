theory rmq_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin_Interface"
begin

definition Power2 :: "int \<Rightarrow> int" where
  "Power2 j = Coqlib.zpow 2 j"
definition RangeMaxValue :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "RangeMaxValue l lo hi ans \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) (\<lambda>k. (lo \<le> k \<and> k < hi) \<and> (0 \<le> k \<and> k < Zlength l)) (\<lambda>k. Znth k l 0) ans"
definition STCellRangeMax :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "STCellRangeMax l st_ls K i j \<longleftrightarrow> RangeMaxValue l i (i + Power2 j) (Znth (i*K+j) st_ls 0)"
definition STZeroPrefix :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "STZeroPrefix st_ls bound \<longleftrightarrow> list_all ((=) 0) (sublist 0 bound st_ls)"
definition STBasePrefix :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "STBasePrefix l st_ls K n bound \<longleftrightarrow> (\<forall>i. 0 \<le> i \<and> i < bound \<longrightarrow> STCellRangeMax l st_ls K i 0)"
definition STBuiltBeforeLevel :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "STBuiltBeforeLevel l st_ls K n level \<longleftrightarrow> (\<forall>i j. 0 \<le> i \<and> 0 \<le> j \<and> j < level \<and> i + Power2 j \<le> n \<longrightarrow> STCellRangeMax l st_ls K i j)"
definition STLevelPrefix :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "STLevelPrefix l st_ls K n j bound \<longleftrightarrow> (\<forall>i. 0 \<le> i \<and> i < bound \<and> i + Power2 j \<le> n \<longrightarrow> STCellRangeMax l st_ls K i j)"
definition STBuilt :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "STBuilt l st_ls K n \<longleftrightarrow> STBuiltBeforeLevel l st_ls K n K"

lemma isabelle_rmq_range_max_characterization:
  "RangeMaxValue l lo hi ans \<longleftrightarrow>
    (\<exists>k. lo \<le> k \<and> k < hi \<and> 0 \<le> k \<and> k < Zlength l \<and> ans = Znth k l 0) \<and>
    (\<forall>k. lo \<le> k \<and> k < hi \<and> 0 \<le> k \<and> k < Zlength l \<longrightarrow> Znth k l 0 \<le> ans)"
  unfolding RangeMaxValue_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def by auto

lemma worker_Power2_nonneg: "0 \<le> Power2 j"
  by (simp add: Power2_def Coqlib.zpow_def)

lemma worker_Power2_bound_lt_30:
  fixes j K :: int
  assumes "K \<le> 30" "j < K"
  shows "Power2 j \<le> 536870912"
proof (cases "j < 0")
  case True then show ?thesis by (simp add: Power2_def Coqlib.zpow_def)
next
  case False
  have B: "nat j \<le> 29" using assms False by simp
  have "(2::int)^nat j \<le> 2^29" by (rule power_increasing[OF B]) simp
  then show ?thesis using False by (simp add: Power2_def Coqlib.zpow_def)
qed

lemma worker_Power2_double_int_bound_30:
  "K \<le> 30 \<Longrightarrow> j < K \<Longrightarrow> Power2 j * 2 \<le> 2147483647"
  using worker_Power2_bound_lt_30[of K j] by linarith

lemma worker_Power2_plus_n_int_bound_30:
  fixes j K n i :: int
  assumes "K \<le> 30" "j < K" "n \<le> 100000" "i \<le> n"
  shows "i + Power2 j \<le> 2147483647"
  using worker_Power2_bound_lt_30[OF assms(1,2)] assms(3,4) by linarith

lemma STZeroPrefix_replace_zero_step:
  assumes "STZeroPrefix st_ls idx" "idx < Zlength st_ls"
  shows "STZeroPrefix (replace_Znth idx 0 st_ls) (idx+1)"
proof (cases "idx < 0")
  case True then show ?thesis by (simp add: STZeroPrefix_def sublist_def)
next
  case False
  have BI: "nat idx < length st_ls" using assms(2) False by simp
  have old: "\<And>p. p < nat idx \<Longrightarrow> st_ls ! p = 0"
    using assms(1) False BI unfolding STZeroPrefix_def sublist_def list_all_length by simp
  show ?thesis using assms(2) False old
    unfolding STZeroPrefix_def sublist_def replace_Znth_def replace_nth_def
    by (auto simp: list_all_length nth_list_update nat_add_distrib)
qed

lemma worker_Power2_0_1: "Power2 0 = 1"
  by (simp add: Power2_def Coqlib.zpow_def)

lemma worker_STBasePrefix_write_base_step:
  fixes K n i :: int
  assumes "Zlength l = n" "Zlength st_ls = n*K" "0 < K" "0 \<le> i" "i < n"
    "0 \<le> i*K" "i*K < n*K" "STBasePrefix l st_ls K n i"
  shows "STBasePrefix l (replace_Znth (i*K) (Znth i l 0) st_ls) K n (i+1)"
proof (unfold STBasePrefix_def, intro allI impI)
  fix p :: int assume P: "0 \<le> p \<and> p < i+1"
  show "STCellRangeMax l (replace_Znth (i*K) (Znth i l 0) st_ls) K p 0"
  proof (cases "p=i")
    case True
    have R: "Znth (i*K) (replace_Znth (i*K) (Znth i l 0) st_ls) 0 = Znth i l 0"
      by (rule Znth_replace_Znth_Same; use assms in auto)
    show ?thesis using True assms(1,4,5) R unfolding STCellRangeMax_def
      by (auto simp: worker_Power2_0_1 isabelle_rmq_range_max_characterization; linarith)
  next
    case False
    have p: "0 \<le> p" "p < i" using P False by linarith+
    have mul: "p*K < i*K" using p(2) assms(3) by (rule mult_strict_right_mono)
    have nonneg: "0 \<le> p*K" using p(1) assms(3) by (simp add: mult_nonneg_nonneg)
    have D: "Znth (p*K) (replace_Znth (i*K) (Znth i l 0) st_ls) 0 = Znth (p*K) st_ls 0"
      by (rule Znth_replace_Znth_Diff; use assms mul nonneg in auto)
    show ?thesis using assms(8) p D unfolding STBasePrefix_def STCellRangeMax_def by auto
  qed
qed

lemma worker_STBasePrefix_complete_level1:
  assumes "i \<ge> n" "i \<le> n" "STBasePrefix l st_ls K n i"
  shows "STBuiltBeforeLevel l st_ls K n 1"
proof (unfold STBuiltBeforeLevel_def, intro allI impI)
  fix p j assume H: "0 \<le> p \<and> 0 \<le> j \<and> j < 1 \<and> p + Power2 j \<le> n"
  have J: "j=0" using H by linarith
  have P: "0 \<le> p \<and> p < i" using H assms(1,2)
    unfolding J by (simp add: worker_Power2_0_1; linarith)
  show "STCellRangeMax l st_ls K p j" using assms(3) P J unfolding STBasePrefix_def by auto
qed

lemma Power2_pos: "0 \<le> k \<Longrightarrow> 0 < Power2 k"
  by (simp add: Power2_def Coqlib.zpow_def)

lemma Power2_sub1_double:
  assumes "1 \<le> j"
  shows "Power2 j = Power2 (j-1) + Power2 (j-1)"
proof -
  have N: "nat j = Suc (nat (j-1))" using assms by simp
  show ?thesis using assms by (simp add: Power2_def Coqlib.zpow_def N power_Suc algebra_simps)
qed

lemma cell_index_mod:
  fixes row K col :: int
  assumes "0 < K" "0 \<le> col \<and> col < K"
  shows "(row*K+col) mod K = col"
  using assms by (simp add: mod_add_left_eq)

lemma cell_index_col_eq:
  fixes row1 row2 K col1 col2 :: int
  assumes "0 < K" "0 \<le> col1 \<and> col1 < K" "0 \<le> col2 \<and> col2 < K"
    "row1*K+col1 = row2*K+col2"
  shows "col1=col2"
  using arg_cong[OF assms(4), of "\<lambda>z. z mod K"] cell_index_mod[OF assms(1,2), of row1]
    cell_index_mod[OF assms(1,3), of row2] by simp

lemma cell_index_diff_col_neq:
  fixes row1 row2 K col1 col2 :: int
  assumes "0 < K" "0 \<le> col1 \<and> col1 < K" "0 \<le> col2 \<and> col2 < K" "col1 \<noteq> col2"
  shows "row1*K+col1 \<noteq> row2*K+col2"
  using cell_index_col_eq[OF assms(1-3)] assms(4) by blast

lemma cell_index_same_col_eq:
  fixes row1 row2 K col :: int
  assumes "0 < K" "row1*K+col = row2*K+col"
  shows "row1=row2"
  using assms by auto

lemma cell_index_same_col_neq:
  fixes row1 row2 K col :: int
  assumes "0 < K" "row1 \<noteq> row2"
  shows "row1*K+col \<noteq> row2*K+col"
  using cell_index_same_col_eq[OF assms(1)] assms(2) by blast

lemma STCellRangeMax_replace_other:
  assumes "STCellRangeMax l st K row col" "0 \<le> idx \<and> idx < Zlength st"
    "0 \<le> row*K+col \<and> row*K+col < Zlength st" "idx \<noteq> row*K+col"
  shows "STCellRangeMax l (replace_Znth idx v st) K row col"
  using assms unfolding STCellRangeMax_def by (simp add: Znth_replace_Znth_Diff)

lemma STBuiltBeforeLevel_replace_level_cell:
  assumes B: "STBuiltBeforeLevel l st K n level" and L: "level < K"
    and I: "0 \<le> row*K+level \<and> row*K+level < Zlength st"
    and V: "\<forall>row0 col. 0 \<le> row0 \<and> 0 \<le> col \<and> col < level \<and> row0+Power2 col \<le> n \<longrightarrow> 0 \<le> row0*K+col \<and> row0*K+col < Zlength st"
  shows "STBuiltBeforeLevel l (replace_Znth (row*K+level) v st) K n level"
proof (unfold STBuiltBeforeLevel_def, intro allI impI)
  fix row0 col assume H: "0 \<le> row0 \<and> 0 \<le> col \<and> col < level \<and> row0+Power2 col \<le> n"
  have D: "row*K+level \<noteq> row0*K+col"
    by (rule cell_index_diff_col_neq; use H L in linarith)
  show "STCellRangeMax l (replace_Znth (row*K+level) v st) K row0 col"
    by (rule STCellRangeMax_replace_other[OF _ I _ D]; use B V H in \<open>auto simp: STBuiltBeforeLevel_def\<close>)
qed

lemma isabelle_rmq_range_max_union:
  assumes "RangeMaxValue l lo mid a" "RangeMaxValue l lo2 hi b"
    "lo \<le> lo2" "lo2 \<le> mid" "mid \<le> hi"
  shows "RangeMaxValue l lo hi (max a b)"
proof -
  let ?P = "\<lambda>k. (lo \<le> k \<and> k < mid) \<and> (0 \<le> k \<and> k < Zlength l)"
  let ?Q = "\<lambda>k. (lo2 \<le> k \<and> k < hi) \<and> (0 \<le> k \<and> k < Zlength l)"
  let ?R = "\<lambda>k. (lo \<le> k \<and> k < hi) \<and> (0 \<le> k \<and> k < Zlength l)"
  have C: "\<forall>k. (?P k \<or> ?Q k) \<longleftrightarrow> ?R k" using assms(3-5) by (auto; linarith)
  have U: "MaxMin.max_value_of_subset (\<le>) ?R (\<lambda>k. Znth k l 0) (MaxMin.le_max (\<le>) a b)"
    by (rule MaxMin.max_union[OF Zle_TotalOrder _ _ C]; use assms(1,2) in \<open>simp add: RangeMaxValue_def\<close>)
  show ?thesis using U by (simp add: RangeMaxValue_def MaxMin.le_max_def ord.max_def max_def)
qed

lemma RangeMaxValue_join_max:
  assumes "1 \<le> j" "half = Power2 (j-1)"
    "RangeMaxValue l i (i+Power2 (j-1)) a"
    "RangeMaxValue l (i+half) (i+half+Power2 (j-1)) b"
  shows "RangeMaxValue l i (i+Power2 j) (max a b)"
  using isabelle_rmq_range_max_union[OF assms(3,4)] worker_Power2_nonneg[of "j-1"] assms(1,2)
    Power2_sub1_double[OF assms(1)] by (simp add: algebra_simps)

lemma RangeMaxValue_join_left:
  assumes "1 \<le> j" "half = Power2 (j-1)" "a \<ge> b"
    "RangeMaxValue l i (i+Power2 (j-1)) a" "RangeMaxValue l (i+half) (i+half+Power2 (j-1)) b"
  shows "RangeMaxValue l i (i+Power2 j) a"
  using RangeMaxValue_join_max[OF assms(1,2,4,5)] assms(3) by simp

lemma RangeMaxValue_join_right:
  assumes "1 \<le> j" "half = Power2 (j-1)" "a < b"
    "RangeMaxValue l i (i+Power2 (j-1)) a" "RangeMaxValue l (i+half) (i+half+Power2 (j-1)) b"
  shows "RangeMaxValue l i (i+Power2 j) b"
  using RangeMaxValue_join_max[OF assms(1,2,4,5)] assms(3) by simp

lemma STCellRangeMax_extend_by_left_max:
  assumes "1 \<le> j" "half = Power2 (j-1)" "0 \<le> i*K+j \<and> i*K+j < Zlength st"
    "a = Znth (i*K+(j-1)) st 0" "b = Znth ((i+half)*K+(j-1)) st 0" "a \<ge> b"
    "STCellRangeMax l st K i (j-1)" "STCellRangeMax l st K (i+half) (j-1)"
  shows "STCellRangeMax l (replace_Znth (i*K+j) a st) K i j"
  unfolding STCellRangeMax_def
  using RangeMaxValue_join_left[OF assms(1,2,6)] assms(3-5,7,8)
  by (simp add: STCellRangeMax_def Znth_replace_Znth_Same)

lemma STCellRangeMax_extend_by_right_max:
  assumes "1 \<le> j" "half = Power2 (j-1)" "0 \<le> i*K+j \<and> i*K+j < Zlength st"
    "a = Znth (i*K+(j-1)) st 0" "b = Znth ((i+half)*K+(j-1)) st 0" "a < b"
    "STCellRangeMax l st K i (j-1)" "STCellRangeMax l st K (i+half) (j-1)"
  shows "STCellRangeMax l (replace_Znth (i*K+j) b st) K i j"
  unfolding STCellRangeMax_def
  using RangeMaxValue_join_right[OF assms(1,2,6)] assms(3-5,7,8)
  by (simp add: STCellRangeMax_def Znth_replace_Znth_Same)

lemma isabelle_rmq_earlier_row_index:
  fixes row i K j :: int
  assumes "0 \<le> row" "row < i" "1 \<le> j" "j < K" "i*K+j < Zlength st"
  shows "0 \<le> row*K+j" "row*K+j < Zlength st" "row*K+j \<noteq> i*K+j"
proof -
  have K: "0 < K" using assms by linarith
  have A: "0 \<le> row*K" by (rule mult_nonneg_nonneg; use assms K in linarith)
  have B: "row*K < i*K" by (rule mult_strict_right_mono[OF assms(2) K])
  show "0 \<le> row*K+j" "row*K+j < Zlength st" "row*K+j \<noteq> i*K+j" using assms A B by linarith+
qed

lemma STLevelPrefix_extend_by_left_max:
  assumes "1 \<le> j" "j < K" "half = Power2 (j-1)" "0 \<le> i*K+j \<and> i*K+j < Zlength st"
    "a = Znth (i*K+(j-1)) st 0" "b = Znth ((i+half)*K+(j-1)) st 0" "a \<ge> b"
    "STLevelPrefix l st K n j i" "STCellRangeMax l st K i (j-1)" "STCellRangeMax l st K (i+half) (j-1)"
  shows "STLevelPrefix l (replace_Znth (i*K+j) a st) K n j (i+1)"
proof (unfold STLevelPrefix_def, intro allI impI)
  fix row assume H: "0 \<le> row \<and> row < i+1 \<and> row+Power2 j \<le> n"
  show "STCellRangeMax l (replace_Znth (i*K+j) a st) K row j"
  proof (cases "row=i")
    case True then show ?thesis by (simp add: STCellRangeMax_extend_by_left_max[OF assms(1,3-7,9,10)])
  next
    case False
    have R: "row < i" using H False by linarith
    have B: "0 \<le> row*K+j" "row*K+j < Zlength st" "row*K+j \<noteq> i*K+j"
      by (rule isabelle_rmq_earlier_row_index[OF _ R assms(1,2)]; use H assms(4) in auto)+
    show ?thesis by (rule STCellRangeMax_replace_other[OF _ assms(4)]; use assms(8) H R B in \<open>auto simp: STLevelPrefix_def\<close>)
  qed
qed

lemma STLevelPrefix_extend_by_right_max:
  assumes "1 \<le> j" "j < K" "half = Power2 (j-1)" "0 \<le> i*K+j \<and> i*K+j < Zlength st"
    "a = Znth (i*K+(j-1)) st 0" "b = Znth ((i+half)*K+(j-1)) st 0" "a < b"
    "STLevelPrefix l st K n j i" "STCellRangeMax l st K i (j-1)" "STCellRangeMax l st K (i+half) (j-1)"
  shows "STLevelPrefix l (replace_Znth (i*K+j) b st) K n j (i+1)"
proof (unfold STLevelPrefix_def, intro allI impI)
  fix row assume H: "0 \<le> row \<and> row < i+1 \<and> row+Power2 j \<le> n"
  show "STCellRangeMax l (replace_Znth (i*K+j) b st) K row j"
  proof (cases "row=i")
    case True then show ?thesis by (simp add: STCellRangeMax_extend_by_right_max[OF assms(1,3-7,9,10)])
  next
    case False
    have R: "row < i" using H False by linarith
    have B: "0 \<le> row*K+j" "row*K+j < Zlength st" "row*K+j \<noteq> i*K+j"
      by (rule isabelle_rmq_earlier_row_index[OF _ R assms(1,2)]; use H assms(4) in auto)+
    show ?thesis by (rule STCellRangeMax_replace_other[OF _ assms(4)]; use assms(8) H R B in \<open>auto simp: STLevelPrefix_def\<close>)
  qed
qed

lemma STLevelPrefix_exit_to_built_step:
  assumes "STBuiltBeforeLevel l st_ls K n j" "STLevelPrefix l st_ls K n j bound"
    "len = Power2 j" "bound+len > n"
  shows "STBuiltBeforeLevel l st_ls K n (j+1)"
proof (unfold STBuiltBeforeLevel_def, intro allI impI)
  fix p q assume H: "0 \<le> p \<and> 0 \<le> q \<and> q < j+1 \<and> p+Power2 q \<le> n"
  show "STCellRangeMax l st_ls K p q"
  proof (cases "q < j")
    case True then show ?thesis using H assms(1) unfolding STBuiltBeforeLevel_def by auto
  next
    case False
    have Q: "q=j" using H False by linarith
    have P: "p < bound" using H assms(3,4) unfolding Q by linarith
    show ?thesis using H Q P assms(2) unfolding STLevelPrefix_def by auto
  qed
qed

lemma Power2_step:
  assumes "0 \<le> j"
  shows "Power2 j * 2 = Power2 (j+1)"
  using assms by (simp add: Power2_def Coqlib.zpow_def nat_add_distrib power_Suc algebra_simps)

lemma Power2_step_query:
  "0 \<le> k \<Longrightarrow> Power2 (k+1) = Power2 k * 2"
  by (simp add: Power2_step)

lemma QueryLogBounds_init:
  fixes K n left right :: int
  assumes "1 \<le> n" "1 \<le> K" "n < Power2 K" "0 \<le> left" "left \<le> right" "right < n"
  shows "1 \<le> right-left+1 \<and> right-left+1 \<le> n \<and> 1 \<le> K \<and> n < Power2 K \<and> 0 \<le> (0::int) \<and> 0 < K \<and> 1 \<le> (1::int)"
  using assms by linarith

lemma QueryLogLoopState_init:
  fixes left right :: int
  assumes "0 \<le> left" "left \<le> right"
  shows "0 \<le> (0::int) \<and> 1 = Power2 0 \<and> Power2 0 \<le> right-left+1"
  using assms by (simp add: worker_Power2_0_1)

lemma QueryLogBounds_step:
  fixes K n len k pow :: int
  assumes "pow*2 \<le> len"
    "1 \<le> len \<and> len \<le> n \<and> 1 \<le> K \<and> n < Power2 K \<and> 0 \<le> k \<and> k < K \<and> 1 \<le> pow"
    "0 \<le> k \<and> pow = Power2 k \<and> Power2 k \<le> len"
  shows "1 \<le> len \<and> len \<le> n \<and> 1 \<le> K \<and> n < Power2 K \<and> 0 \<le> k+1 \<and> k+1 < K \<and> 1 \<le> pow*2"
proof -
  have S: "Power2 (k+1) = pow*2" using Power2_step_query[of k] assms(3) by simp
  have "k+1 \<noteq> K" using S assms by auto
  then show ?thesis using assms by linarith
qed

lemma QueryLogLoopState_step:
  fixes len k pow :: int
  assumes "pow*2 \<le> len" "0 \<le> k \<and> pow = Power2 k \<and> Power2 k \<le> len"
  shows "0 \<le> k+1 \<and> pow*2 = Power2 (k+1) \<and> Power2 (k+1) \<le> len"
  using assms Power2_step[of k] by auto

lemma RangeMaxValue_sparse_query_max:
  fixes K len left right j pow a b :: int
  assumes "len = right-left+1" "a = Znth (left*K+j) st_l 0" "b = Znth ((right-pow+1)*K+j) st_l 0"
    "(0 \<le> j \<and> pow = Power2 j \<and> Power2 j \<le> len) \<and> len < Power2 (j+1)"
    "STCellRangeMax l st_l K left j" "STCellRangeMax l st_l K (right-pow+1) j"
  shows "\<forall>n::int. RangeMaxValue l left (right+1) (max a b)"
proof -
  have L: "RangeMaxValue l left (left+pow) a" and R: "RangeMaxValue l (right-pow+1) (right+1) b"
    using assms(2-6) unfolding STCellRangeMax_def by auto
  have S: "Power2 (j+1) = 2*pow" using assms(4) Power2_step_query[of j] by simp
  have "RangeMaxValue l left (right+1) (max a b)"
    by (rule isabelle_rmq_range_max_union[OF L R]; use assms(1,4) S in linarith)
  then show ?thesis by simp
qed

lemma RangeMaxValue_sparse_query_left:
  fixes K len left right j pow a b :: int
  assumes "len = right-left+1" "a = Znth (left*K+j) st_l 0" "b = Znth ((right-pow+1)*K+j) st_l 0"
    "(0 \<le> j \<and> pow = Power2 j \<and> Power2 j \<le> len) \<and> len < Power2 (j+1)"
    "STCellRangeMax l st_l K left j" "STCellRangeMax l st_l K (right-pow+1) j" "a \<ge> b"
  shows "\<forall>n::int. RangeMaxValue l left (right+1) a"
  using RangeMaxValue_sparse_query_max[OF assms(1-6)] assms(7) by simp

lemma RangeMaxValue_sparse_query_right:
  fixes K len left right j pow a b :: int
  assumes "len = right-left+1" "a = Znth (left*K+j) st_l 0" "b = Znth ((right-pow+1)*K+j) st_l 0"
    "(0 \<le> j \<and> pow = Power2 j \<and> Power2 j \<le> len) \<and> len < Power2 (j+1)"
    "STCellRangeMax l st_l K left j" "STCellRangeMax l st_l K (right-pow+1) j" "a < b"
  shows "\<forall>n::int. RangeMaxValue l left (right+1) b"
  using RangeMaxValue_sparse_query_max[OF assms(1-6)] assms(7) by simp

end
