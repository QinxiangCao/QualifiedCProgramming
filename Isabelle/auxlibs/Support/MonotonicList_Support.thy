theory MonotonicList_Support
  imports AUXLib.ListLib
begin

lemma monotonic_support_all:
  "list_all P xs \<longleftrightarrow> (\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> P (Znth i xs d))"
proof
  assume h: "list_all P xs"
  show "\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> P (Znth i xs d)"
  proof (intro allI impI)
    fix i assume b: "0 \<le> i \<and> i < Zlength xs"
    have "nat i < length xs" using b by (auto simp: Zlength_def nat_less_iff)
    then show "P (Znth i xs d)" using h
      by (simp add: Znth_def list_all_iff)
  qed
next
  assume h: "\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> P (Znth i xs d)"
  show "list_all P xs"
    unfolding list_all_iff
  proof (intro ballI)
    fix x assume "x \<in> set xs"
    then obtain n where n: "n < length xs" "xs ! n = x" by (auto simp: in_set_conv_nth)
    show "P x" using h[rule_format, of "int n"] n by (simp add: Znth_def Zlength_def)
  qed
qed

lemma monotonic_support_index:
  "sorted_wrt R (xs::int list) \<longleftrightarrow>
    (\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength xs \<longrightarrow>
      R (Znth i xs 0) (Znth j xs 0))"
proof
  assume h: "sorted_wrt R xs"
  show "\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength xs \<longrightarrow> R (Znth i xs 0) (Znth j xs 0)"
  proof (intro allI impI)
    fix i j :: int assume b: "0 \<le> i" "i < j" "j < Zlength xs"
    have ij: "nat i < nat j" and jl: "nat j < length xs"
      using b by (auto simp: Zlength_def nat_less_iff)
    have "R (xs ! nat i) (xs ! nat j)" by (rule sorted_wrt_nth_less[OF h ij jl])
    moreover have "nat i < length xs" using ij jl by arith
    ultimately show "R (Znth i xs 0) (Znth j xs 0)" using jl by (simp add: Znth_def)
  qed
next
  assume h: "\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength xs \<longrightarrow> R (Znth i xs 0) (Znth j xs 0)"
  show "sorted_wrt R xs" unfolding sorted_wrt_iff_nth_less
  proof (intro allI impI)
    fix i j :: nat assume b: "i < j" "j < length xs"
    have il: "i < length xs" using b by arith
    show "R (xs ! i) (xs ! j)" using h[rule_format, of "int i" "int j"] b il
      by (simp add: Znth_def Zlength_def)
  qed
qed

lemma monotonic_support_weak_index:
  assumes refl: "\<And>x. R x x"
  shows "sorted_wrt R (xs::int list) \<longleftrightarrow>
    (\<forall>i j. 0 \<le> i \<longrightarrow> i \<le> j \<longrightarrow> j < Zlength xs \<longrightarrow>
      R (Znth i xs 0) (Znth j xs 0))"
  unfolding monotonic_support_index using refl
  by (metis less_le_not_le order_eq_iff)

lemma monotonic_support_adjacent:
  assumes trans: "\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
  shows "sorted_wrt R (xs::int list) \<longleftrightarrow>
    (\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength xs \<longrightarrow> R (Znth i xs 0) (Znth (i+1) xs 0))"
proof -
  have t: "transp R" by (rule transpI; rule trans)
  show ?thesis unfolding sorted_wrt_iff_nth_Suc_transp[OF t]
  proof
    assume h: "\<forall>i. Suc i < length xs \<longrightarrow> R (xs ! i) (xs ! Suc i)"
    show "\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength xs \<longrightarrow> R (Znth i xs 0) (Znth (i+1) xs 0)"
    proof (intro allI impI)
      fix i :: int assume b: "0 \<le> i" "i+1 < Zlength xs"
      have ni: "nat (i+1) = Suc (nat i)" using b by simp
      have jl: "nat (i+1) < length xs" using b by (simp add: Zlength_def nat_less_iff)
      have il: "nat i < length xs" using ni jl by arith
      show "R (Znth i xs 0) (Znth (i+1) xs 0)" using h[rule_format, of "nat i"] ni jl il
        by (simp add: Znth_def)
    qed
  next
    assume h: "\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength xs \<longrightarrow> R (Znth i xs 0) (Znth (i+1) xs 0)"
    show "\<forall>i. Suc i < length xs \<longrightarrow> R (xs ! i) (xs ! Suc i)"
    proof (intro allI impI)
      fix i assume b: "Suc i < length xs"
      have il: "i < length xs" using b by arith
      show "R (xs ! i) (xs ! Suc i)" using h[rule_format, of "int i"] b il
        by (simp add: Znth_def Zlength_def nat_add_distrib)
    qed
  qed
qed

lemma monotonic_support_le_index:
  "sorted_wrt (\<le>) (xs::int list) \<longleftrightarrow>
    (\<forall>i j. 0 \<le> i \<longrightarrow> i \<le> j \<longrightarrow> j < Zlength xs \<longrightarrow> Znth i xs 0 \<le> Znth j xs 0)"
  by (rule monotonic_support_weak_index; rule order_refl)

lemma monotonic_support_ge_index:
  "sorted_wrt (\<lambda>x y. y \<le> x) (xs::int list) \<longleftrightarrow>
    (\<forall>i j. 0 \<le> i \<longrightarrow> i \<le> j \<longrightarrow> j < Zlength xs \<longrightarrow> Znth j xs 0 \<le> Znth i xs 0)"
  by (rule monotonic_support_weak_index; rule order_refl)

lemma monotonic_support_gt_index:
  "sorted_wrt (\<lambda>x y. y < x) (xs::int list) \<longleftrightarrow>
    (\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength xs \<longrightarrow> Znth j xs 0 < Znth i xs 0)"
  by (rule monotonic_support_index)

lemma monotonic_support_increasing:
  "increasing xs \<longleftrightarrow> sorted_wrt (\<le>) xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
    using Cons.IH increasing_aux_head_le_all_In[of xs x]
      increasing_aux_tail_increasing[of xs x]
    by (cases xs) (auto simp: list_all_iff)
qed

lemma monotonic_support_decreasing:
  "decreasing xs \<longleftrightarrow> sorted_wrt (\<lambda>x y. y \<le> x) xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
    using Cons.IH decreasing_aux_head_ge_all_In[of xs x]
      decreasing_aux_tail_decreasing[of xs x]
    by (cases xs) (auto simp: list_all_iff)
qed

lemma monotonic_support_strict_decreasing:
  "strict_decreasing xs \<longleftrightarrow> sorted_wrt (\<lambda>x y. y < x) xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
    using Cons.IH strict_decreasing_aux_head_gt_all_In[of xs x]
      strict_decreasing_aux_tail_strict_decreasing[of xs x]
    by (cases xs) (auto simp: list_all_iff)
qed

end
