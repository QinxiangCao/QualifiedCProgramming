theory rod_cutting_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "AUXLib.ListLib" "MaxMinLib.MaxMin"
begin

definition RodCutPlan :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "RodCutPlan rod_len pieces \<longleftrightarrow> 0 \<le> rod_len \<and>
    list_all (\<lambda>piece. 1 \<le> piece \<and> piece \<le> rod_len) pieces \<and>
    ListLib.sum pieces = rod_len"

definition RodCutPlanRevenue :: "int list \<Rightarrow> int list \<Rightarrow> int" where
  "RodCutPlanRevenue price pieces = ListLib.sum (map (\<lambda>piece. Znth piece price 0) pieces)"

definition RodCutOptimalRevenue :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "RodCutOptimalRevenue price rod_len answer \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) (RodCutPlan rod_len) (RodCutPlanRevenue price) answer"

definition RodCutRevenueTable :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "RodCutRevenueTable price revenue limit_len \<longleftrightarrow>
    (\<forall>rod_len. 0 \<le> rod_len \<and> rod_len < limit_len \<longrightarrow>
      RodCutOptimalRevenue price rod_len (Znth rod_len revenue 0))"

definition RodCutScanBest :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "RodCutScanBest price revenue rod_len next_piece best \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>)
      (\<lambda>v. v = 0 \<or> (\<exists>piece. 1 \<le> piece \<and> piece < next_piece \<and>
        v = Znth piece price 0 + Znth (rod_len-piece) revenue 0)) (\<lambda>v. v) best"

lemma rod_cut_scan_best_default_iff:
  "RodCutScanBest price revenue rod_len next_piece best \<longleftrightarrow>
    MaxMin.max_value_of_subset_with_default (\<le>)
      (\<lambda>piece. 1 \<le> piece \<and> piece < next_piece)
      (\<lambda>piece. Znth piece price 0 + Znth (rod_len-piece) revenue 0) 0 best"
  unfolding RodCutScanBest_def MaxMin.max_value_of_subset_with_default_def
    MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
  by (auto; fastforce)

lemma rod_cut_scan_best_step__scan_transitions:
  fixes f :: "int \<Rightarrow> int"
  assumes I: "1 \<le> i"
    and OLD: "MaxMin.max_value_of_subset_with_default (\<le>) (\<lambda>piece. 1 \<le> piece \<and> piece < i) f 0 best"
    and NEXT: "(best \<le> f i \<and> next_best = f i) \<or> (f i \<le> best \<and> next_best = best)"
  shows "MaxMin.max_value_of_subset_with_default (\<le>) (\<lambda>piece. 1 \<le> piece \<and> piece < i+1) f 0 next_best"
proof -
  have DOMAIN: "(1 \<le> p \<and> p < i+1) \<longleftrightarrow> ((1 \<le> p \<and> p < i) \<or> p=i)" for p
    using I by linarith
  have NONNEG: "0 \<le> best" using OLD
    unfolding MaxMin.max_value_of_subset_with_default_def by auto
  have UPPER: "f p \<le> best" if "1 \<le> p" "p < i" for p
    using OLD that unfolding MaxMin.max_value_of_subset_with_default_def
      MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def by auto
  have ATTAIN: "best=0 \<or> (\<exists>p. 1 \<le> p \<and> p<i \<and> f p=best)"
    using OLD unfolding MaxMin.max_value_of_subset_with_default_def
      MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def by auto
  consider (1) "best \<le> f i \<and> next_best = f i"
    | (2) "f i \<le> best \<and> next_best = best" using NEXT by blast
  then show ?thesis
  proof cases
    case 1
    have BOUND: "f p \<le> f i" if "1 \<le> p \<and> p<i+1" for p
    proof -
      have "(1 \<le> p \<and> p<i) \<or> p=i" using that DOMAIN by blast
      then show ?thesis using UPPER[of p] 1 by (auto intro: order_trans)
    qed
    have FI: "0 \<le> f i" using NONNEG 1 by linarith
    show ?thesis unfolding MaxMin.max_value_of_subset_with_default_def
      MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
      using 1 I FI BOUND by (intro disjI1 conjI; auto intro!: exI[where x=i])
  next
    case 2
    have BOUND: "f p \<le> best" if "1 \<le> p \<and> p<i+1" for p
    proof -
      have "(1 \<le> p \<and> p<i) \<or> p=i" using that DOMAIN by blast
      then show ?thesis using UPPER[of p] 2 by auto
    qed
    consider (1) "best=0" | (2) "\<exists>p. 1 \<le> p \<and> p<i \<and> f p=best"
      using ATTAIN by blast
    then show ?thesis
    proof cases
      case 1
      show ?thesis unfolding MaxMin.max_value_of_subset_with_default_def
        using 1 2 BOUND by auto
    next
      case 2
      then obtain p where P: "1 \<le> p" "p<i" "f p=best" by blast
      have MEM: "1 \<le> p \<and> p<i+1" using P by linarith
      show ?thesis unfolding MaxMin.max_value_of_subset_with_default_def
        MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
        using P MEM NONNEG BOUND \<open>f i \<le> best \<and> next_best = best\<close>
        by (intro disjI1 conjI; auto intro!: exI[where x=p])
    qed
  qed
qed

lemma rod_cut_positive_sum_nonnegative__table_extension:
  assumes "list_all (\<lambda>piece::int. 1 \<le> piece) parts"
  shows "0 \<le> ListLib.sum parts"
  using assms by (induction parts) (auto simp: ListLib.sum_def)

lemma rod_cut_positive_sum_member_bound__table_extension:
  assumes POS: "list_all (\<lambda>p::int. 1 \<le> p) parts" and MEM: "piece \<in> set parts"
  shows "piece \<le> ListLib.sum parts"
  using POS MEM
proof (induction parts)
  case Nil then show ?case by simp
next
  case (Cons p parts)
  have T: "0 \<le> ListLib.sum parts"
    using Cons.prems(1) rod_cut_positive_sum_nonnegative__table_extension by simp
  show ?case using Cons T by (auto simp: ListLib.sum_def; linarith)
qed

lemma rod_cut_plan_tail__table_extension:
  assumes PLAN: "RodCutPlan rod_len (piece # tail)"
  shows "RodCutPlan (rod_len-piece) tail"
proof -
  have B: "1 \<le> piece \<and> piece \<le> rod_len"
    and T: "list_all (\<lambda>q. 1 \<le> q \<and> q \<le> rod_len) tail"
    and SUM: "piece + ListLib.sum tail = rod_len"
    using PLAN unfolding RodCutPlan_def by (auto simp: ListLib.sum_def)
  have POS: "list_all (\<lambda>q. 1 \<le> q) tail" using T by (auto simp: list_all_iff)
  have BOUND: "q \<le> rod_len-piece" if "q \<in> set tail" for q
    using rod_cut_positive_sum_member_bound__table_extension[OF POS that] SUM by linarith
  show ?thesis using B T SUM BOUND unfolding RodCutPlan_def by (auto simp: list_all_iff)
qed

lemma rod_cut_optimal_revenue_step__table_extension:
  assumes LEN: "1 \<le> rod_len" and PRICE: "0 \<le> Znth rod_len price 0"
    and TABLE: "RodCutRevenueTable price revenue rod_len"
    and SCAN: "RodCutScanBest price revenue rod_len (rod_len+1) best"
  shows "RodCutOptimalRevenue price rod_len best"
proof -
  have T: "RodCutOptimalRevenue price k (Znth k revenue 0)"
    if "0 \<le> k" "k < rod_len" for k
    using TABLE that unfolding RodCutRevenueTable_def by blast
  have ZERO_PLAN: "pieces = []" if "RodCutPlan 0 pieces" for pieces
    using that unfolding RodCutPlan_def by (cases pieces) auto
  have ZERO: "Znth 0 revenue 0 = 0"
  proof -
    have OPT: "RodCutOptimalRevenue price 0 (Znth 0 revenue 0)"
      by (rule T) (use LEN in linarith)+
    obtain pieces where P: "RodCutPlan 0 pieces"
      and V: "RodCutPlanRevenue price pieces = Znth 0 revenue 0"
      using OPT unfolding RodCutOptimalRevenue_def MaxMin.max_value_of_subset_def
        MaxMin.max_object_of_subset_def by blast
    have "pieces=[]" by (rule ZERO_PLAN[OF P])
    then show ?thesis using V by (simp add: RodCutPlanRevenue_def ListLib.sum_def)
  qed
  have SCAN_BOUND: "Znth piece price 0 + Znth (rod_len-piece) revenue 0 \<le> best"
    if "1 \<le> piece" "piece \<le> rod_len" for piece
    using SCAN that unfolding RodCutScanBest_def MaxMin.max_value_of_subset_def
      MaxMin.max_object_of_subset_def by (auto; fastforce)
  have BEST: "best = 0 \<or> (\<exists>piece. 1 \<le> piece \<and> piece < rod_len+1 \<and>
    best = Znth piece price 0 + Znth (rod_len-piece) revenue 0)"
    using SCAN unfolding RodCutScanBest_def MaxMin.max_value_of_subset_def
      MaxMin.max_object_of_subset_def by auto
  have UPPER: "RodCutPlanRevenue price pieces \<le> best" if PLAN: "RodCutPlan rod_len pieces" for pieces
  proof (cases pieces)
    case Nil then show ?thesis using PLAN LEN unfolding RodCutPlan_def ListLib.sum_def by simp
  next
    case (Cons first rest)
    have F: "1 \<le> first \<and> first \<le> rod_len" using PLAN Cons unfolding RodCutPlan_def by simp
    have REST: "RodCutPlan (rod_len-first) rest" using PLAN Cons rod_cut_plan_tail__table_extension by blast
    have OPT: "RodCutOptimalRevenue price (rod_len-first) (Znth (rod_len-first) revenue 0)"
      by (rule T) (use F in linarith)+
    have R: "RodCutPlanRevenue price rest \<le> Znth (rod_len-first) revenue 0"
      using OPT REST unfolding RodCutOptimalRevenue_def MaxMin.max_value_of_subset_def
        MaxMin.max_object_of_subset_def by fastforce
    show ?thesis using SCAN_BOUND[of first] F R Cons
      by (simp add: RodCutPlanRevenue_def ListLib.sum_def; linarith)
  qed
  have ATTAIN: "\<exists>pieces. RodCutPlan rod_len pieces \<and> RodCutPlanRevenue price pieces = best"
  proof (cases "best=0")
    case True
    have SINGLE: "RodCutPlan rod_len [rod_len]" using LEN unfolding RodCutPlan_def by (simp add: ListLib.sum_def)
    have EQ: "RodCutPlanRevenue price [rod_len] = best"
      using SCAN_BOUND[OF LEN order_refl] PRICE ZERO True
      by (simp add: RodCutPlanRevenue_def ListLib.sum_def; linarith)
    show ?thesis using SINGLE EQ by blast
  next
    case False
    obtain piece where P: "1 \<le> piece" "piece < rod_len+1"
      "best = Znth piece price 0 + Znth (rod_len-piece) revenue 0" using BEST False by blast
    have OPT: "RodCutOptimalRevenue price (rod_len-piece) (Znth (rod_len-piece) revenue 0)"
      by (rule T) (use P in linarith)+
    obtain tail where TP: "RodCutPlan (rod_len-piece) tail"
      and TV: "RodCutPlanRevenue price tail = Znth (rod_len-piece) revenue 0"
      using OPT unfolding RodCutOptimalRevenue_def
        MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def by blast
    have PLAN: "RodCutPlan rod_len (piece#tail)" using TP P LEN
      unfolding RodCutPlan_def by (auto simp: ListLib.sum_def list_all_iff; linarith)
    have REV: "RodCutPlanRevenue price (piece#tail) = best" using TV P(3)
      by (simp add: RodCutPlanRevenue_def ListLib.sum_def)
    show ?thesis using PLAN REV by blast
  qed
  show ?thesis using ATTAIN UPPER unfolding RodCutOptimalRevenue_def
    MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def by blast
qed

lemma rod_cut_revenue_table_snoc__table_extension:
  assumes LEN: "1 \<le> rod_len" and SIZE: "Zlength revenue = rod_len"
    and PRICE: "0 \<le> Znth rod_len price 0"
    and TABLE: "RodCutRevenueTable price revenue rod_len"
    and SCAN: "RodCutScanBest price revenue rod_len (rod_len+1) best"
  shows "RodCutRevenueTable price (revenue@[best]) (rod_len+1)"
proof (unfold RodCutRevenueTable_def, intro allI impI)
  fix k assume K: "0 \<le> k \<and> k < rod_len+1"
  show "RodCutOptimalRevenue price k (Znth k (revenue@[best]) 0)"
  proof (cases "k < rod_len")
    case True
    have EQ: "Znth k (revenue@[best]) 0 = Znth k revenue 0"
      by (rule app_Znth1) (use SIZE True K in auto)
    show ?thesis using TABLE K True unfolding RodCutRevenueTable_def EQ by blast
  next
    case False
    have EQ: "k = rod_len" using K False by linarith
    have AT: "Znth rod_len (revenue@[best]) 0 = best"
    proof -
      have "Znth rod_len (revenue@[best]) 0 = Znth (rod_len-Zlength revenue) [best] 0"
        by (rule app_Znth2) (use SIZE in simp)
      then show ?thesis using SIZE by (simp add: Positional.Znth0_cons)
    qed
    show ?thesis unfolding EQ AT by (rule rod_cut_optimal_revenue_step__table_extension[OF LEN PRICE TABLE SCAN])
  qed
qed

lemma rod_cut_optimal_revenue_zero__boundary_states:
  "RodCutOptimalRevenue price 0 0"
proof -
  have EMPTY: "RodCutPlan 0 []" by (simp add: RodCutPlan_def ListLib.sum_def)
  have ONLY: "pieces = []" if "RodCutPlan 0 pieces" for pieces
    using that unfolding RodCutPlan_def by (cases pieces) auto
  have UPPER: "RodCutPlanRevenue price pieces \<le> RodCutPlanRevenue price []"
    if "RodCutPlan 0 pieces" for pieces using ONLY[OF that] by simp
  show ?thesis using EMPTY ONLY unfolding RodCutOptimalRevenue_def
    MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    by (intro exI[where x="[]"]) (use UPPER in \<open>auto simp: RodCutPlanRevenue_def ListLib.sum_def\<close>)
qed

end
