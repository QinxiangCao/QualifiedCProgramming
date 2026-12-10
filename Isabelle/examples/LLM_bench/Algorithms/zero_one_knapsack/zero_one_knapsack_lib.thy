theory zero_one_knapsack_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin_Interface"
begin

definition KnapsackPlanWeight :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackPlanWeight weights picks weight \<longleftrightarrow> weight = ListLib.sum (map (\<lambda>i. Znth i weights 0) picks)"

definition KnapsackPlanValue :: "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackPlanValue weights vals picks amount \<longleftrightarrow> amount = ListLib.sum (map (\<lambda>i. Znth i vals 0) picks)"

definition KnapsackPlan :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackPlan weights vals item_count cap amount \<longleftrightarrow> (\<exists>picks weight.
    distinct picks \<and> list_all (\<lambda>i. 0 \<le> i \<and> i < item_count) picks \<and>
    KnapsackPlanWeight weights picks weight \<and> weight \<le> cap \<and> KnapsackPlanValue weights vals picks amount)"

definition KnapsackMaxValue :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackMaxValue weights vals item_count cap answer \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) (KnapsackPlan weights vals item_count cap) (\<lambda>amount. amount) answer"

definition KnapsackCellCorrect :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackCellCorrect weights vals row col amount \<longleftrightarrow> KnapsackMaxValue weights vals row col amount"

definition KnapsackCellIndex :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "KnapsackCellIndex capacity row col = row * (capacity + 1) + col"

definition KnapsackTablePrefix :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackTablePrefix weights vals capacity dp written \<longleftrightarrow> (\<forall>row col.
    0 \<le> row \<longrightarrow> 0 \<le> col \<and> col \<le> capacity \<longrightarrow>
    0 \<le> KnapsackCellIndex capacity row col \<and> KnapsackCellIndex capacity row col < written \<longrightarrow>
    KnapsackCellCorrect weights vals row col (Znth (KnapsackCellIndex capacity row col) dp 0))"

definition KnapsackRowsDone :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackRowsDone weights vals capacity dp rows_done \<longleftrightarrow>
    KnapsackTablePrefix weights vals capacity dp (rows_done * (capacity + 1))"

definition KnapsackRowProgress :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "KnapsackRowProgress weights vals capacity dp row col \<longleftrightarrow>
    KnapsackTablePrefix weights vals capacity dp (row * (capacity + 1) + col)"

lemma KnapsackRowsDone_to_RowProgress0:
  "0 \<le> capacity \<Longrightarrow> KnapsackRowsDone weights vals capacity dp row \<Longrightarrow>
   KnapsackRowProgress weights vals capacity dp row 0"
  by (simp add: KnapsackRowsDone_def KnapsackRowProgress_def)

lemma KnapsackRowProgress_end_to_RowsDone:
  "col = capacity + 1 \<Longrightarrow> KnapsackRowProgress weights vals capacity dp row col \<Longrightarrow>
   KnapsackRowsDone weights vals capacity dp (row+1)"
  by (simp add: KnapsackRowsDone_def KnapsackRowProgress_def algebra_simps)

lemma KnapsackRowProgress_index_bound:
  "Zlength dp = row*(capacity+1)+col \<Longrightarrow> KnapsackRowProgress weights vals capacity dp row col \<Longrightarrow>
   0 \<le> idx \<and> idx < row*(capacity+1)+col \<Longrightarrow> 0 \<le> idx \<and> idx < Zlength dp"
  by simp

lemma KnapsackRowProgress_lookup_cell:
  "KnapsackRowProgress weights vals capacity dp row col \<Longrightarrow> 0 \<le> lookup_row \<Longrightarrow>
   0 \<le> lookup_col \<and> lookup_col \<le> capacity \<Longrightarrow>
   0 \<le> KnapsackCellIndex capacity lookup_row lookup_col \<and>
   KnapsackCellIndex capacity lookup_row lookup_col < row*(capacity+1)+col \<Longrightarrow>
   KnapsackCellCorrect weights vals lookup_row lookup_col (Znth (KnapsackCellIndex capacity lookup_row lookup_col) dp 0)"
  unfolding KnapsackRowProgress_def KnapsackTablePrefix_def by blast

lemma KnapsackRowsDone_index_bound:
  "Zlength dp = rows_done*(capacity+1) \<Longrightarrow> KnapsackRowsDone weights vals capacity dp rows_done \<Longrightarrow>
   0 \<le> idx \<and> idx < rows_done*(capacity+1) \<Longrightarrow> 0 \<le> idx \<and> idx < Zlength dp"
  by simp

lemma KnapsackRowsDone_lookup_cell:
  "KnapsackRowsDone weights vals capacity dp rows_done \<Longrightarrow> 0 \<le> lookup_row \<Longrightarrow>
   0 \<le> lookup_col \<and> lookup_col \<le> capacity \<Longrightarrow>
   0 \<le> KnapsackCellIndex capacity lookup_row lookup_col \<and>
   KnapsackCellIndex capacity lookup_row lookup_col < rows_done*(capacity+1) \<Longrightarrow>
   KnapsackCellCorrect weights vals lookup_row lookup_col (Znth (KnapsackCellIndex capacity lookup_row lookup_col) dp 0)"
  unfolding KnapsackRowsDone_def KnapsackTablePrefix_def by blast

lemma Forall_Z_lt_0_nil:
  "list_all (\<lambda>i::int. 0 \<le> i \<and> i<0) l \<Longrightarrow> l=[]"
  by (cases l) auto

lemma sum_map_weights_nonnegative:
  assumes W: "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 1 \<le> Znth k weights 0"
    and P: "list_all (\<lambda>i. 0 \<le> i \<and> i<n) picks"
  shows "0 \<le> ListLib.sum (map (\<lambda>i. Znth i weights 0) picks)"
  using P by (induction picks) (use W in \<open>auto simp: ListLib.sum_def\<close>)

lemma KnapsackPlan_empty:
  "0 \<le> item_count \<and> item_count \<le> Zlength weights \<Longrightarrow> Zlength weights = Zlength vals \<Longrightarrow>
   0 \<le> cap \<Longrightarrow> KnapsackPlan weights vals item_count cap 0"
  unfolding KnapsackPlan_def KnapsackPlanWeight_def KnapsackPlanValue_def
  by (intro exI[where x="[]"] exI[where x=0]) (simp add: ListLib.sum_def)

lemma KnapsackPlan_row0_value_zero:
  assumes "KnapsackPlan weights vals 0 cap amount"
  shows "amount=0"
proof -
  obtain picks weight where P: "list_all (\<lambda>i. 0 \<le> i \<and> i<0) picks"
    "KnapsackPlanValue weights vals picks amount" using assms unfolding KnapsackPlan_def by blast
  have "picks=[]" by (rule Forall_Z_lt_0_nil[OF P(1)])
  then show ?thesis using P(2) by (simp add: KnapsackPlanValue_def ListLib.sum_def)
qed

lemma KnapsackPlan_col0_value_zero:
  assumes W: "\<forall>k. 0 \<le> k \<and> k<item_count \<longrightarrow> 1 \<le> Znth k weights 0"
    and V: "KnapsackPlan weights vals item_count 0 amount"
  shows "amount=0"
proof -
  obtain picks weight where P: "list_all (\<lambda>i. 0 \<le> i \<and> i<item_count) picks"
    "KnapsackPlanWeight weights picks weight" "weight \<le> 0" "KnapsackPlanValue weights vals picks amount"
    using V unfolding KnapsackPlan_def by blast
  show ?thesis
  proof (cases picks)
    case Nil then show ?thesis using P(4) by (simp add: KnapsackPlanValue_def ListLib.sum_def)
  next
    case (Cons p ps)
    have R: "0 \<le> p \<and> p<item_count" and T: "list_all (\<lambda>i. 0 \<le> i \<and> i<item_count) ps"
      using P(1) Cons by auto
    have A: "1 \<le> Znth p weights 0" using W R by blast
    have B: "0 \<le> ListLib.sum (map (\<lambda>i. Znth i weights 0) ps)"
      by (rule sum_map_weights_nonnegative[OF W T])
    have "weight = Znth p weights 0 + ListLib.sum (map (\<lambda>i. Znth i weights 0) ps)"
      using P(2) Cons by (simp add: KnapsackPlanWeight_def ListLib.sum_def)
    then show ?thesis using A B P(3) by linarith
  qed
qed

lemma KnapsackCellCorrect_row0_zero:
  "0 \<le> cap \<Longrightarrow> Zlength weights = Zlength vals \<Longrightarrow> KnapsackCellCorrect weights vals 0 cap 0"
  unfolding KnapsackCellCorrect_def KnapsackMaxValue_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
  by (auto intro!: exI[where x=0] intro: KnapsackPlan_empty simp: Zlength_def dest: KnapsackPlan_row0_value_zero)

lemma KnapsackCellCorrect_col0_zero:
  "0 \<le> item_count \<and> item_count \<le> Zlength weights \<Longrightarrow> Zlength weights = Zlength vals \<Longrightarrow>
   (\<forall>k. 0 \<le> k \<and> k<item_count \<longrightarrow> 1 \<le> Znth k weights 0) \<Longrightarrow>
   KnapsackCellCorrect weights vals item_count 0 0"
  unfolding KnapsackCellCorrect_def KnapsackMaxValue_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
  by (auto intro!: exI[where x=0] intro: KnapsackPlan_empty dest: KnapsackPlan_col0_value_zero)

lemma knapsack_index_unique:
  fixes r i c j C :: int
  assumes "0 \<le> C" "0 \<le> c \<and> c \<le> C" "0 \<le> j \<and> j \<le> C"
    "r*(C+1)+c = i*(C+1)+j"
  shows "r=i \<and> c=j"
proof -
  have P: "0<C+1" using assms by linarith
  have CD: "c div (C+1)=0" using assms(2) by (intro div_pos_pos_trivial) linarith+
  have JD: "j div (C+1)=0" using assms(3) by (intro div_pos_pos_trivial) linarith+
  have R: "(r*(C+1)+c) div (C+1)=r" using P CD by simp
  have I: "(i*(C+1)+j) div (C+1)=i" using P JD by simp
  have "r=i" using R I assms(4) by simp
  then show ?thesis using assms(4) by simp
qed

lemma KnapsackRowProgress_append_cell:
  assumes L: "Zlength dp = KnapsackCellIndex capacity row col"
    and P: "KnapsackRowProgress weights vals capacity dp row col"
    and C: "0 \<le> col \<and> col \<le> capacity"
    and V: "KnapsackCellCorrect weights vals row col amount"
  shows "KnapsackRowProgress weights vals capacity (dp@[amount]) row (col+1)"
  unfolding KnapsackRowProgress_def KnapsackTablePrefix_def
proof (intro allI impI)
  fix r c
  assume R: "0 \<le> r" and CC: "0 \<le> c \<and> c \<le> capacity"
    and B: "0 \<le> KnapsackCellIndex capacity r c \<and> KnapsackCellIndex capacity r c < row*(capacity+1)+(col+1)"
  show "KnapsackCellCorrect weights vals r c (Znth (KnapsackCellIndex capacity r c) (dp@[amount]) 0)"
  proof (cases "KnapsackCellIndex capacity r c < Zlength dp")
    case True
    have BOLD: "0 \<le> KnapsackCellIndex capacity r c \<and> KnapsackCellIndex capacity r c < row*(capacity+1)+col"
      using B True L unfolding KnapsackCellIndex_def by linarith
    have PP: "\<forall>rr cc. 0 \<le> rr \<longrightarrow> 0 \<le> cc \<and> cc \<le> capacity \<longrightarrow>
      0 \<le> KnapsackCellIndex capacity rr cc \<and> KnapsackCellIndex capacity rr cc < row*(capacity+1)+col \<longrightarrow>
      KnapsackCellCorrect weights vals rr cc (Znth (KnapsackCellIndex capacity rr cc) dp 0)"
      using P unfolding KnapsackRowProgress_def KnapsackTablePrefix_def .
    have OLD: "KnapsackCellCorrect weights vals r c (Znth (KnapsackCellIndex capacity r c) dp 0)"
      by (rule PP[rule_format, OF R CC BOLD])
    have NB: "nat (KnapsackCellIndex capacity r c) < length dp" using True B by (auto simp: nat_less_iff)
    have "Znth (KnapsackCellIndex capacity r c) (dp@[amount]) 0 = Znth (KnapsackCellIndex capacity r c) dp 0"
      using NB by (simp add: Positional.Znth_def nth_append)
    then show ?thesis using OLD by simp
  next
    case False
    have E: "KnapsackCellIndex capacity r c = KnapsackCellIndex capacity row col"
      using False B L unfolding KnapsackCellIndex_def by linarith
    have RC: "r=row \<and> c=col" using knapsack_index_unique[where C=capacity and c=c and j=col and r=r and i=row] C CC E
      unfolding KnapsackCellIndex_def by auto
    have EQL: "KnapsackCellIndex capacity r c = Zlength dp" using L E by simp
    have EQ: "Znth (KnapsackCellIndex capacity r c) (dp@[amount]) 0 = amount"
      unfolding EQL Positional.Znth_def Zlength_def by (simp add: nth_append)
    show ?thesis using RC EQ V by simp
  qed
qed

lemma append_zero_range:
  fixes dp :: "int list" and k :: int
  assumes R: "\<forall>i. 0 \<le> i \<and> i<Zlength dp \<longrightarrow> 0 \<le> Znth i dp 0 \<and> Znth i dp 0 \<le> 4000000"
    and K: "0 \<le> k \<and> k<Zlength (dp@[0])"
  shows "0 \<le> Znth k (dp@[0]) 0 \<and> Znth k (dp@[0]) 0 \<le> 4000000"
proof (cases "k<Zlength dp")
  case True
  have RK: "0 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> 4000000" using R K True by blast
  have NB: "nat k<length dp" using K True by (auto simp: nat_less_iff)
  show ?thesis using RK NB by (simp add: Positional.Znth_def nth_append)
next
  case False
  have EQ: "k=Zlength dp" using K False by (simp add: Zlength_def; linarith)
  show ?thesis unfolding EQ Positional.Znth_def Zlength_def by (simp add: nth_append)
qed

lemma Z_index_unique:
  "0 \<le> (C::int) \<Longrightarrow> 0 \<le> c \<and> c \<le> C \<Longrightarrow> 0 \<le> j \<and> j \<le> C \<Longrightarrow>
   r*(C+1)+c=i*(C+1)+j \<Longrightarrow> r=i \<and> c=j"
  by (rule knapsack_index_unique)

lemma NoDup_remove_Z: "distinct (l::int list) \<Longrightarrow> distinct (removeAll x l)"
  by (rule distinct_removeAll)

lemma Forall_remove_Z: "list_all P (l::int list) \<Longrightarrow> list_all P (removeAll x l)"
  by (auto simp: list_all_iff)

lemma sum_map_remove_NoDup:
  "distinct (l::int list) \<Longrightarrow> x \<in> set l \<Longrightarrow>
   ListLib.sum (map f l) = (f x::int) + ListLib.sum (map f (removeAll x l))"
  by (induction l) (auto simp: ListLib.sum_def removeAll_id algebra_simps)

lemma KnapsackPlan_promote_item:
  "item < Zlength weights \<Longrightarrow> KnapsackPlan weights vals item cap amount \<Longrightarrow>
   KnapsackPlan weights vals (item+1) cap amount"
proof -
  assume I: "item<Zlength weights" and P: "KnapsackPlan weights vals item cap amount"
  obtain picks weight where Q: "distinct picks" "list_all (\<lambda>i. 0 \<le> i \<and> i<item) picks"
    "KnapsackPlanWeight weights picks weight" "weight \<le> cap" "KnapsackPlanValue weights vals picks amount"
    using P unfolding KnapsackPlan_def by blast
  show ?thesis unfolding KnapsackPlan_def
    by (intro exI[where x=picks] exI[where x=weight]) (use Q in \<open>auto simp: list_all_iff\<close>)
qed

lemma KnapsackPlan_add_item:
  assumes I: "0 \<le> item \<and> item<Zlength weights" and W: "0 \<le> w"
    and L: "Zlength weights=Zlength vals" and WW: "w=Znth item weights 0" and VV: "v=Znth item vals 0"
    and P: "KnapsackPlan weights vals item (cap-w) amount"
  shows "KnapsackPlan weights vals (item+1) cap (amount+v)"
proof -
  obtain picks weight where Q: "distinct picks" "list_all (\<lambda>i. 0 \<le> i \<and> i<item) picks"
    "KnapsackPlanWeight weights picks weight" "weight \<le> cap-w" "KnapsackPlanValue weights vals picks amount"
    using P unfolding KnapsackPlan_def by blast
  have NOT: "item \<notin> set picks" using Q(2) by (auto simp: list_all_iff)
  show ?thesis unfolding KnapsackPlan_def
    by (intro exI[where x="item#picks"] exI[where x="w+weight"])
      (use Q NOT I WW VV in \<open>auto simp: list_all_iff KnapsackPlanWeight_def KnapsackPlanValue_def ListLib.sum_def; linarith\<close>)
qed

lemma sum_map_nonneg:
  "(\<forall>x::int. x \<in> set l \<longrightarrow> 0 \<le> f x) \<Longrightarrow> 0 \<le> ListLib.sum (map f l)"
  by (induction l) (auto simp: ListLib.sum_def)

lemma KnapsackPlan_split_last_item:
  assumes I: "0 \<le> item \<and> item<Zlength weights" and L: "Zlength weights=Zlength vals"
    and W: "w=Znth item weights 0" and V: "v=Znth item vals 0"
    and N: "\<forall>k. 0 \<le> k \<and> k<Zlength weights \<longrightarrow> 0 \<le> Znth k weights 0"
    and P: "KnapsackPlan weights vals (item+1) cap amount"
  shows "(\<exists>old_value. KnapsackPlan weights vals item (cap-w) old_value \<and> amount=old_value+v) \<or>
    KnapsackPlan weights vals item cap amount"
proof -
  obtain picks weight where Q: "distinct picks" "list_all (\<lambda>i. 0 \<le> i \<and> i<item+1) picks"
    "KnapsackPlanWeight weights picks weight" "weight \<le> cap" "KnapsackPlanValue weights vals picks amount"
    using P unfolding KnapsackPlan_def by blast
  show ?thesis
  proof (cases "item \<in> set picks")
    case True
    have SW: "ListLib.sum (map (\<lambda>k. Znth k weights 0) picks) = w + ListLib.sum (map (\<lambda>k. Znth k weights 0) (removeAll item picks))"
      using sum_map_remove_NoDup[OF Q(1) True, of "\<lambda>k. Znth k weights 0"] W by simp
    have SV: "ListLib.sum (map (\<lambda>k. Znth k vals 0) picks) = v + ListLib.sum (map (\<lambda>k. Znth k vals 0) (removeAll item picks))"
      using sum_map_remove_NoDup[OF Q(1) True, of "\<lambda>k. Znth k vals 0"] V by simp
    have R: "list_all (\<lambda>k. 0 \<le> k \<and> k<item) (removeAll item picks)"
      using Q(2) by (auto simp: list_all_iff; linarith)
    have D: "distinct (removeAll item picks)" by (rule NoDup_remove_Z[OF Q(1)])
    have WE: "weight-w = ListLib.sum (map (\<lambda>k. Znth k weights 0) (removeAll item picks))"
      using SW Q(3) unfolding KnapsackPlanWeight_def by linarith
    have VE: "amount-v = ListLib.sum (map (\<lambda>k. Znth k vals 0) (removeAll item picks))"
      using SV Q(5) unfolding KnapsackPlanValue_def by linarith
    have OLD: "KnapsackPlan weights vals item (cap-w) (amount-v)"
      unfolding KnapsackPlan_def
      by (intro exI[where x="removeAll item picks"] exI[where x="weight-w"])
        (use D R WE VE Q(4) in \<open>auto simp: KnapsackPlanWeight_def KnapsackPlanValue_def\<close>)
    show ?thesis using OLD by auto
  next
    case False
    have R: "list_all (\<lambda>k. 0 \<le> k \<and> k<item) picks"
    proof (unfold list_all_iff, intro ballI)
      fix k assume K: "k \<in> set picks"
      have KR: "0 \<le> k \<and> k<item+1" using Q(2) K by (simp add: list_all_iff)
      have NE: "k \<noteq> item" using False K by auto
      show "0 \<le> k \<and> k<item" using KR NE by presburger
    qed
    have "KnapsackPlan weights vals item cap amount" unfolding KnapsackPlan_def
      by (intro exI[where x=picks] exI[where x=weight]) (use Q R in auto)
    then show ?thesis by blast
  qed
qed

lemma knapsack_cell_iff:
  "KnapsackCellCorrect weights vals item cap amount \<longleftrightarrow>
   KnapsackPlan weights vals item cap amount \<and> (\<forall>b. KnapsackPlan weights vals item cap b \<longrightarrow> b \<le> amount)"
  by (auto simp: KnapsackCellCorrect_def KnapsackMaxValue_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def)

lemma KnapsackCellCorrect_take_better:
  assumes I: "0 \<le> item \<and> item<Zlength weights" and L: "Zlength weights=Zlength vals"
    and W: "w=Znth item weights 0" and V: "v=Znth item vals 0" and NN: "0 \<le> w"
    and N: "\<forall>k. 0 \<le> k \<and> k<Zlength weights \<longrightarrow> 0 \<le> Znth k weights 0"
    and A: "KnapsackCellCorrect weights vals item j without"
    and B: "KnapsackCellCorrect weights vals item (j-w) prev" and C: "without<prev+v"
  shows "KnapsackCellCorrect weights vals (item+1) j (prev+v)"
proof -
  have P: "KnapsackPlan weights vals (item+1) j (prev+v)"
    by (rule KnapsackPlan_add_item[OF I NN L W V]) (use B in \<open>simp add: knapsack_cell_iff\<close>)
  have U: "b \<le> prev+v" if "KnapsackPlan weights vals (item+1) j b" for b
    using KnapsackPlan_split_last_item[OF I L W V N that] A B C
    unfolding knapsack_cell_iff by (elim disjE exE conjE; blast intro: add_right_mono order_trans less_imp_le)
  show ?thesis using P U by (simp add: knapsack_cell_iff)
qed

lemma KnapsackCellCorrect_keep_without_when_better_or_equal:
  assumes I: "0 \<le> item \<and> item<Zlength weights" and L: "Zlength weights=Zlength vals"
    and W: "w=Znth item weights 0" and V: "v=Znth item vals 0" and NN: "0 \<le> w"
    and N: "\<forall>k. 0 \<le> k \<and> k<Zlength weights \<longrightarrow> 0 \<le> Znth k weights 0"
    and A: "KnapsackCellCorrect weights vals item j without"
    and B: "KnapsackCellCorrect weights vals item (j-w) prev" and C: "prev+v \<le> without"
  shows "KnapsackCellCorrect weights vals (item+1) j without"
proof -
  have P: "KnapsackPlan weights vals (item+1) j without"
    by (rule KnapsackPlan_promote_item[OF I(1)[THEN conjunct2]]) (use A in \<open>simp add: knapsack_cell_iff\<close>)
  have U: "b \<le> without" if "KnapsackPlan weights vals (item+1) j b" for b
    using KnapsackPlan_split_last_item[OF I L W V N that] A B C
    unfolding knapsack_cell_iff by (elim disjE exE conjE; blast intro: add_right_mono order_trans)
  show ?thesis using P U by (simp add: knapsack_cell_iff)
qed

lemma KnapsackCellCorrect_too_heavy:
  assumes I: "0 \<le> item \<and> item<Zlength weights" and L: "Zlength weights=Zlength vals"
    and W: "w=Znth item weights 0" and V: "v=Znth item vals 0" and H: "j<w"
    and N: "\<forall>k. 0 \<le> k \<and> k<Zlength weights \<longrightarrow> 0 \<le> Znth k weights 0"
    and A: "KnapsackCellCorrect weights vals item j without"
  shows "KnapsackCellCorrect weights vals (item+1) j without"
proof -
  have P: "KnapsackPlan weights vals (item+1) j without"
    by (rule KnapsackPlan_promote_item[OF I[THEN conjunct2]]) (use A in \<open>simp add: knapsack_cell_iff\<close>)
  have BAD: False if "KnapsackPlan weights vals item (j-w) b" for b
  proof -
    have INPUT: "KnapsackPlan weights vals item (j-w) b" by (rule that)
    obtain picks weight where Q: "list_all (\<lambda>k. 0 \<le> k \<and> k<item) picks"
      "KnapsackPlanWeight weights picks weight" "weight \<le> j-w"
      using INPUT unfolding KnapsackPlan_def by blast
    have NN: "0 \<le> ListLib.sum (map (\<lambda>k. Znth k weights 0) picks)"
      by (rule sum_map_nonneg) (use N Q(1) I in \<open>auto simp: list_all_iff\<close>)
    show False using NN Q H unfolding KnapsackPlanWeight_def by linarith
  qed
  have U: "b \<le> without" if "KnapsackPlan weights vals (item+1) j b" for b
    using KnapsackPlan_split_last_item[OF I L W V N that] BAD A unfolding knapsack_cell_iff by blast
  show ?thesis using P U by (simp add: knapsack_cell_iff)
qed

lemma Forall_range_incl_seq:
  "0 \<le> n \<Longrightarrow> list_all (\<lambda>i::int. 0 \<le> i \<and> i<n) picks \<Longrightarrow>
   set picks \<subseteq> set (map int [0..<nat n])"
proof -
  assume N: "0 \<le> n" and P: "list_all (\<lambda>i::int. 0 \<le> i \<and> i<n) picks"
  show ?thesis
  proof
    fix x assume X: "x \<in> set picks"
    have B: "0 \<le> x \<and> x<n" using P X by (auto simp: list_all_iff)
    have NX: "nat x < nat n" using B N by linarith
    have EX: "int (nat x)=x" using B by simp
    have MEM: "nat x \<in> set [0..<nat n]" using NX by simp
    have IM: "int (nat x) \<in> int ` set [0..<nat n]" by (rule imageI[OF MEM])
    show "x \<in> set (map int [0..<nat n])" using IM unfolding set_map EX .
  qed
qed

lemma NoDup_Forall_range_length_le:
  assumes N: "0 \<le> n" and D: "distinct picks"
    and P: "list_all (\<lambda>i::int. 0 \<le> i \<and> i<n) picks"
  shows "int (length picks) \<le> n"
proof -
  have S: "set picks \<subseteq> {0..<n}" using P by (auto simp: list_all_iff)
  have "card (set picks) \<le> card {0..<n}" by (rule card_mono[OF _ S]) simp
  then have "length picks \<le> nat n" using D by (simp add: distinct_card)
  then show ?thesis using N by linarith
qed

lemma sum_map_values_bound:
  assumes P: "list_all (\<lambda>i::int. 0 \<le> i \<and> i<n) picks"
    and B: "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k vals 0 \<and> Znth k vals 0 \<le> b"
  shows "0 \<le> ListLib.sum (map (\<lambda>i. Znth i vals 0) picks) \<and>
    ListLib.sum (map (\<lambda>i. Znth i vals 0) picks) \<le> Zlength picks*b"
  using P
proof (induction picks)
  case Nil then show ?case by (simp add: ListLib.sum_def Zlength_def)
next
  case (Cons x xs)
  have X: "0 \<le> Znth x vals 0 \<and> Znth x vals 0 \<le> b" using B Cons.prems by simp
  have IH: "0 \<le> ListLib.sum (map (\<lambda>i. Znth i vals 0) xs) \<and>
    ListLib.sum (map (\<lambda>i. Znth i vals 0) xs) \<le> Zlength xs*b" using Cons by simp
  show ?case using X IH by (simp add: ListLib.sum_def Zlength_def algebra_simps; linarith)
qed

lemma KnapsackCellCorrect_value_bound:
  assumes L: "Zlength vals=n" and I: "item \<le> n" and N: "0 \<le> n \<and> n \<le> 300"
    and B: "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k vals 0 \<and> Znth k vals 0 \<le> 10000"
    and C: "KnapsackCellCorrect weights vals item cap amount"
  shows "0 \<le> amount \<and> amount \<le> 4000000"
proof -
  obtain picks weight where P: "distinct picks" "list_all (\<lambda>k. 0 \<le> k \<and> k<item) picks"
    "KnapsackPlanValue weights vals picks amount" using C unfolding knapsack_cell_iff KnapsackPlan_def by blast
  have PN: "list_all (\<lambda>k. 0 \<le> k \<and> k<n) picks" using P(2) I by (auto simp: list_all_iff)
  have LEN: "int (length picks) \<le> n" by (rule NoDup_Forall_range_length_le[OF N[THEN conjunct1] P(1) PN])
  note S = sum_map_values_bound[OF PN B]
  show ?thesis using S LEN N P(3) unfolding KnapsackPlanValue_def Zlength_def by linarith
qed

lemma KnapsackRowProgress_append_cell_recurrence:
  "0 \<le> col \<and> col \<le> capacity \<Longrightarrow> KnapsackRowProgress weights vals capacity dp row col \<Longrightarrow>
   Zlength dp=row*(capacity+1)+col \<Longrightarrow> KnapsackCellCorrect weights vals row col amount \<Longrightarrow>
   KnapsackRowProgress weights vals capacity (dp@[amount]) row (col+1)"
  by (rule KnapsackRowProgress_append_cell) (simp_all add: KnapsackCellIndex_def)

end
