theory P017_753A_santa_claus_and_candies_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition CandyAllocation :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "CandyAllocation n xs \<longleftrightarrow> list_all (\<lambda>x. x > 0) xs \<and> distinct xs \<and> foldr (+) xs 0 = n"
definition Pre :: "int \<Rightarrow> bool" where "Pre n \<longleftrightarrow> True"
definition Spec :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec n out \<longleftrightarrow> MaxMin.max_object_of_subset (\<le>) (CandyAllocation n) Zlength out"
definition triangular :: "int \<Rightarrow> int" where
  "triangular k = k * (k + 1) div 2"
definition CandyPrefix :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "CandyPrefix i xs \<longleftrightarrow> Zlength xs = i \<and> (\<forall>j. 0 \<le> j \<and> j < i \<longrightarrow> Znth j xs 0 = j + 1)"
definition GreedyCandyPlan :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "GreedyCandyPlan n k xs \<longleftrightarrow> Zlength xs = k \<and>
    (\<forall>j. 0 \<le> j \<and> j < k - 1 \<longrightarrow> Znth j xs 0 = j + 1) \<and>
    Znth (k - 1) xs 0 = k + (n - triangular k)"

lemma candy_prefix_last_value__arithmetic_and_prefix:
  fixes i :: int and xs :: "int list"
  shows
  "CandyPrefix i xs \<Longrightarrow> 1 \<le> i \<Longrightarrow> Znth (i - 1) xs 0 = i"
  unfolding CandyPrefix_def by (drule conjunct2; drule spec[where x="i-1"]; simp)

lemma candy_prefix_snoc__arithmetic_and_prefix:
  fixes i :: int and xs :: "int list"
  assumes P: "CandyPrefix i xs" and I: "0 \<le> i"
  shows "CandyPrefix (i+1) (xs @ [i+1])"
proof -
  have L: "Zlength xs = i" using P by (simp add: CandyPrefix_def)
  have V: "\<And>j. 0 \<le> j \<Longrightarrow> j < i \<Longrightarrow> Znth j xs 0 = j+1"
    using P unfolding CandyPrefix_def by blast
  have N: "\<And>j. 0 \<le> j \<Longrightarrow> j < i+1 \<Longrightarrow> Znth j (xs@[i+1]) 0 = j+1"
  proof -
    fix j assume J: "0 \<le> j" "j < i+1"
    show "Znth j (xs@[i+1]) 0 = j+1"
    proof (cases "j < i")
      case True then show ?thesis using J L V by (simp add: app_Znth1)
    next
      case False
      have E: "j=i" using J False by linarith
      have "Znth i (xs@[i+1]) 0 = Znth (i-Zlength xs) [i+1] 0"
        by (rule app_Znth2) (simp only: L)
      then show ?thesis by (simp only: E L diff_self Znth_def; simp)
    qed
  qed
  show ?thesis using L N by (auto simp: CandyPrefix_def Zlength_def)
qed

lemma triangular_succ__greedy_finalization:
  fixes k :: int
  shows
  "triangular (k+1) = triangular k + (k+1)"
proof -
  have E: "(k+1)*(k+1+1) = k*(k+1)+(k+1)*2" by (simp add: algebra_simps)
  show ?thesis unfolding triangular_def by (simp only: E; simp)
qed

lemma triangular_monotone_nonneg__greedy_finalization:
  fixes a b :: int
  assumes "0 \<le> a \<and> a \<le> b"
  shows "triangular a \<le> triangular b"
proof -
  have "a*(a+1) \<le> b*(b+1)" using assms by (intro mult_mono) linarith+
  then show ?thesis unfolding triangular_def by (rule zdiv_mono1) simp
qed

lemma sum_range_succ__greedy_finalization:
  fixes k :: int
  assumes "0 \<le> k"
  shows "Finite_Operations.sum (finite_Z_range 0 k) (\<lambda>i. 0 \<le> i \<and> i < k) (\<lambda>i. i+1) = triangular k"
proof -
  have H: "\<And>m. Finite_Operations.sum (finite_Z_range 0 (int m)) (\<lambda>i. 0 \<le> i \<and> i < int m) (\<lambda>i. i+1) = triangular (int m)"
  proof -
    fix m show "Finite_Operations.sum (finite_Z_range 0 (int m)) (\<lambda>i. 0 \<le> i \<and> i < int m) (\<lambda>i. i+1) = triangular (int m)"
    proof (induction m)
      case 0 then show ?case by (simp add: sum_Z_range_empty triangular_def)
    next
      case (Suc m)
      have E: "int (Suc m) = int m+1" by simp
      have R: "Finite_Operations.sum (finite_Z_range 0 (int m+1)) (\<lambda>i. 0 \<le> i \<and> i < int m+1) (\<lambda>i. i+1) =
        Finite_Operations.sum (finite_Z_range 0 (int m)) (\<lambda>i. 0 \<le> i \<and> i < int m) (\<lambda>i. i+1)+(int m+1)"
        by (rule sum_Z_range_extend_right) simp
      show ?case by (simp only: E R Suc.IH triangular_succ__greedy_finalization)
    qed
  qed
  show ?thesis using H[of "nat k"] assms by simp
qed

lemma candy_prefix_sum__greedy_finalization:
  fixes k :: int and xs :: "int list"
  assumes K: "0 \<le> k" and P: "CandyPrefix k xs"
  shows "foldr (+) xs 0 = triangular k"
proof -
  have L: "Zlength xs = k" and V: "\<forall>j. 0 \<le> j \<and> j < k \<longrightarrow> Znth j xs 0 = j+1"
    using P unfolding CandyPrefix_def by auto
  have F: "foldr (+) xs 0 = ListLib.sum xs" by (induction xs) (simp_all add: ListLib.sum_def)
  have E: "ListLib.sum xs = Finite_Operations.sum (finite_Z_range 0 k) (\<lambda>i. 0 \<le> i \<and> i < k) (\<lambda>i. Znth i xs 0)"
    by (simp only: list_sum_as_Z_range_sum L)
  have R: "Finite_Operations.sum (finite_Z_range 0 k) (\<lambda>i. 0 \<le> i \<and> i < k) (\<lambda>i. Znth i xs 0) =
    Finite_Operations.sum (finite_Z_range 0 k) (\<lambda>i. 0 \<le> i \<and> i < k) (\<lambda>i. i+1)"
    by (rule sum_Z_range_ext) (use V in blast)
  show ?thesis by (simp only: F E R sum_range_succ__greedy_finalization[OF K])
qed

lemma sum_replace_Znth__greedy_finalization:
  fixes xs :: "int list" and i v :: int
  shows
  "0 \<le> i \<and> i < Zlength xs \<Longrightarrow>
   foldr (+) (replace_Znth i v xs) 0 = foldr (+) xs 0 - Znth i xs 0 + v"
proof -
  assume I: "0 \<le> i \<and> i < Zlength xs"
  have B: "nat i < length xs" using I by auto
  have H: "\<And>(ys::int list) p. p < length ys \<Longrightarrow>
      foldr (+) (ys[p:=v]) 0 = foldr (+) ys 0 - ys!p + v"
  proof -
    fix ys :: "int list" and p :: nat
    show "p < length ys \<Longrightarrow> foldr (+) (ys[p:=v]) 0 = foldr (+) ys 0 - ys!p + v"
    proof (induction ys arbitrary: p)
      case Nil then show ?case by simp
    next
      case (Cons a ys) then show ?case by (cases p) (simp_all add: algebra_simps)
    qed
  qed
  show ?thesis using H[OF B] B
    by (simp add: replace_Znth_def replace_nth_def Znth_def)
qed

lemma sum_permutation__greedy_finalization:
  fixes xs ys :: "int list"
  shows
  "mset xs = mset ys \<Longrightarrow> foldr (+) xs (0::int) = foldr (+) ys 0"
  by (metis sum_list.eq_foldr sum_mset_sum_list)

lemma sorted_distinct_sum_lower_general__greedy_finalization:
  fixes b :: int and xs :: "int list"
  shows
  "ListLib.increasing xs \<Longrightarrow> distinct xs \<Longrightarrow> list_all (\<lambda>x. b \<le> x) xs \<Longrightarrow>
   Zlength xs * b + triangular (Zlength xs - 1) \<le> foldr (+) xs 0"
proof (induction xs arbitrary: b)
  case Nil then show ?case by (simp add: Zlength_def triangular_def)
next
  case (Cons a xs)
  have A: "b \<le> a" and ND: "a \<notin> set xs" "distinct xs"
    using Cons.prems by auto
  have IA: "ListLib.increasing_aux xs a" using Cons.prems by simp
  have IL: "ListLib.increasing xs" by (rule increasing_aux_tail_increasing[OF IA])
  have LB: "list_all (\<lambda>x. b+1 \<le> x) xs"
  proof (unfold list_all_iff, intro ballI)
    fix x assume X: "x \<in> set xs"
    have "a \<le> x" by (rule increasing_aux_head_le_all_In[OF IA X])
    moreover have "a \<noteq> x" using X ND by auto
    ultimately show "b+1 \<le> x" using A by linarith
  qed
  have IH: "Zlength xs*(b+1)+triangular (Zlength xs-1) \<le> foldr (+) xs 0"
    by (rule Cons.IH[OF IL ND(2) LB])
  have T: "triangular (Zlength xs) = triangular (Zlength xs-1)+Zlength xs"
    using triangular_succ__greedy_finalization[of "Zlength xs-1"] by simp
  show ?case using IH A T by (simp add: Zlength_def algebra_simps; linarith)
qed

lemma distinct_positive_sum_lower__greedy_finalization:
  fixes xs :: "int list"
  assumes P: "list_all (\<lambda>x. x > 0) xs" and D: "distinct xs"
  shows "triangular (Zlength xs) \<le> foldr (+) xs 0"
proof -
  have M: "mset xs = mset (ListLib.sort xs)" by (rule sort_list_perm)
  have DP: "distinct (ListLib.sort xs)" using D mset_eq_imp_distinct_iff[OF M] by simp
  have LP: "list_all (\<lambda>x. 1 \<le> x) (ListLib.sort xs)"
    using P mset_eq_setD[OF M] by (auto simp: list_all_iff)
  have B: "Zlength (ListLib.sort xs) * 1 + triangular (Zlength (ListLib.sort xs)-1) \<le> foldr (+) (ListLib.sort xs) 0"
    by (rule sorted_distinct_sum_lower_general__greedy_finalization[OF sort_list_increasing DP LP])
  have L: "Zlength (ListLib.sort xs) = Zlength xs" using mset_eq_length[OF M] by (simp add: Zlength_def)
  have S: "foldr (+) xs 0 = foldr (+) (ListLib.sort xs) 0"
    by (rule sum_permutation__greedy_finalization[OF M])
  have T: "triangular (Zlength xs) = triangular (Zlength xs-1)+Zlength xs"
    using triangular_succ__greedy_finalization[of "Zlength xs-1"] by simp
  have B0: "Zlength xs + triangular (Zlength xs-1) \<le> foldr (+) xs 0"
    using B by (simp only: L mult_1_right S[symmetric])
  show ?thesis using B0 T by linarith
qed

lemma greedy_candy_plan_spec__greedy_finalization:
  fixes n k used :: int and written :: "int list"
  assumes K: "1 \<le> k" and U: "used = triangular k" and N: "used \<le> n"
    and NEXT: "n < used+(k+1)" and P: "CandyPrefix k written"
  shows "let out = replace_Znth (k-1) (Znth (k-1) written 0+(n-used)) written in
    GreedyCandyPlan n k out \<and> Spec n out"
proof -
  let ?out = "replace_Znth (k-1) (Znth (k-1) written 0+(n-used)) written"
  have L: "Zlength written = k" and V: "\<forall>j. 0 \<le> j \<and> j < k \<longrightarrow> Znth j written 0 = j+1"
    using P unfolding CandyPrefix_def by auto
  have IDX: "0 \<le> k-1 \<and> k-1 < Zlength written" using K L by linarith
  have OL: "Zlength ?out = k" by (simp only: ListLib.Zlength_replace_Znth L)
  have OV: "\<And>j. 0 \<le> j \<Longrightarrow> j < k-1 \<Longrightarrow> Znth j ?out 0 = j+1"
  proof -
    fix j assume J: "0 \<le> j" "j < k-1"
    have R: "Znth j ?out 0 = Znth j written 0"
      by (rule Znth_replace_Znth_Diff) (use IDX L J in linarith)+
    have B: "0 \<le> j \<and> j < k" using J by linarith
    have "Znth j written 0 = j+1" using V B by blast
    then show "Znth j ?out 0 = j+1" using R by simp
  qed
  have LAST: "Znth (k-1) ?out 0 = k+(n-triangular k)"
    using Znth_replace_Znth_Same[OF IDX[THEN conjunct1] IDX[THEN conjunct2]] candy_prefix_last_value__arithmetic_and_prefix[OF P K] U by simp
  have READ: "\<And>j. 0 \<le> j \<Longrightarrow> j < k \<Longrightarrow>
    Znth j ?out 0 = (if j < k-1 then j+1 else k+(n-triangular k))"
  proof -
    fix j assume J: "0 \<le> j" "j < k"
    show "Znth j ?out 0 = (if j < k-1 then j+1 else k+(n-triangular k))"
    proof (cases "j < k-1")
      case True then show ?thesis using OV[OF J(1) True] by simp
    next
      case False have "j=k-1" using J False by linarith
      then show ?thesis using LAST by simp
    qed
  qed
  have POS: "list_all (\<lambda>x. x > 0) ?out"
  proof (unfold list_all_iff, intro ballI)
    fix x assume "x \<in> set ?out"
    then obtain p where PB: "p < length ?out" and E: "x=?out!p" by (auto simp: in_set_conv_nth)
    have JB: "0 \<le> int p" "int p < k" using PB OL by (auto simp: Zlength_def)
    have "Znth (int p) ?out 0 = x" using E PB by (simp add: Znth_def)
    then show "x>0" using READ[OF JB] K N U by (auto split: if_splits; linarith)
  qed
  have DISTINCT: "distinct ?out"
  proof (unfold distinct_conv_nth, intro allI impI)
    fix p q assume PB: "p < length ?out" and QB: "q < length ?out" and NE: "p \<noteq> q"
    show "?out!p \<noteq> ?out!q"
    proof
    assume EQ: "?out!p=?out!q"
    have PJ: "0 \<le> int p" "int p < k" and QJ: "0 \<le> int q" "int q < k"
      using PB QB OL by (auto simp: Zlength_def)
    have E: "Znth (int p) ?out 0 = Znth (int q) ?out 0" using PB QB EQ by (simp add: Znth_def)
    have "int p = int q" using E READ[OF PJ] READ[OF QJ] PJ QJ N U by (auto split: if_splits; linarith)
    then show False using NE by simp
    qed
  qed
  have SUM0: "foldr (+) written 0 = triangular k"
    by (rule candy_prefix_sum__greedy_finalization[OF _ P]) (use K in linarith)
  have SUM: "foldr (+) ?out 0 = n"
    using sum_replace_Znth__greedy_finalization[where v="Znth (k-1) written 0+(n-used)", OF IDX] SUM0 U by linarith
  have ALLOC: "CandyAllocation n ?out" using POS DISTINCT SUM by (simp add: CandyAllocation_def)
  have MAX: "\<And>ys. CandyAllocation n ys \<Longrightarrow> Zlength ys \<le> Zlength ?out"
  proof -
    fix ys assume Y: "CandyAllocation n ys"
    have LOW: "triangular (Zlength ys) \<le> n"
      using distinct_positive_sum_lower__greedy_finalization Y unfolding CandyAllocation_def by blast
    show "Zlength ys \<le> Zlength ?out"
    proof (rule ccontr)
      assume "\<not> Zlength ys \<le> Zlength ?out"
      then have B: "0 \<le> k+1 \<and> k+1 \<le> Zlength ys" using K OL by linarith
      have "triangular (k+1) \<le> triangular (Zlength ys)"
        by (rule triangular_monotone_nonneg__greedy_finalization[OF B])
      then show False using LOW NEXT U triangular_succ__greedy_finalization[of k] by linarith
    qed
  qed
  have GP: "GreedyCandyPlan n k ?out"
    unfolding GreedyCandyPlan_def using OL OV LAST by blast
  have SP: "Spec n ?out"
    unfolding Spec_def MaxMin.max_object_of_subset_def using ALLOC MAX by blast
  show ?thesis unfolding Let_def by (rule conjI[OF GP SP])
qed

end
