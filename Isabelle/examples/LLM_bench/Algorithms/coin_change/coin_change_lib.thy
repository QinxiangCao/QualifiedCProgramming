theory coin_change_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin" "AUXLib.MonotonicList"
begin

definition ReachableAmount :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "ReachableAmount coins v \<longleftrightarrow> rtranclp (\<lambda>u w. \<exists>c. c \<in> set coins \<and> 0<c \<and> w=u+c) 0 v"

definition MaxReachableAmount :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MaxReachableAmount coins amount ans \<longleftrightarrow> MaxMin.max_value_of_subset (\<le>)
    (\<lambda>v. ReachableAmount coins v \<and> 0\<le>v \<and> v\<le>amount) (\<lambda>v. v) ans"

definition DpPrefixZeroed :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "DpPrefixZeroed dp hi \<longleftrightarrow> Znth 0 dp 0=1 \<and> list_all ((=) 0) (sublist 1 hi dp)"

definition DpReachableTable :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "DpReachableTable coins dp hi \<longleftrightarrow> list_all (\<lambda>flag. flag=0 \<or> flag=1) dp \<and>
    (\<forall>k. 0\<le>k \<and> k<hi \<longrightarrow> (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount coins k))"

definition DpCoinInnerProgress :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "DpCoinInnerProgress prev_coins coin dp j amount \<longleftrightarrow>
    list_all (\<lambda>flag. flag=0 \<or> flag=1) dp \<and>
    (\<forall>k. 0\<le>k \<and> k<j \<longrightarrow> (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount (prev_coins@[coin]) k)) \<and>
    (\<forall>k. j\<le>k \<and> k<amount+1 \<longrightarrow> (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount prev_coins k))"

definition NoReachableAbove :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "NoReachableAbove coins amount res \<longleftrightarrow> (\<forall>k. res<k \<and> k\<le>amount \<longrightarrow> \<not>ReachableAmount coins k)"

lemma ReachableAmount_zero: "ReachableAmount coins 0"
  unfolding ReachableAmount_def by simp

lemma ReachableAmount_add:
  assumes "ReachableAmount coins v" "c\<in>set coins" "0<c"
  shows "ReachableAmount coins (v+c)"
  using assms unfolding ReachableAmount_def by (auto intro: rtranclp.rtrancl_into_rtrancl)

lemma ReachableAmount_ind:
  assumes ZERO: "P 0"
    and STEP: "\<And>v c. ReachableAmount coins v \<Longrightarrow> P v \<Longrightarrow> c\<in>set coins \<Longrightarrow> 0<c \<Longrightarrow> P (v+c)"
    and R: "ReachableAmount coins v"
  shows "P v"
  using R unfolding ReachableAmount_def
proof (induction rule: rtranclp_induct)
  case base show ?case by (rule ZERO)
next
  case (step y z)
  then obtain c where C: "c\<in>set coins" "0<c" "z=y+c" by blast
  have Y: "ReachableAmount coins y" using step.hyps(1) unfolding ReachableAmount_def .
  show ?case unfolding C(3) by (rule STEP[OF Y step.IH C(1,2)])
qed

lemma MaxReachableAmount_intro_no_above:
  assumes "ReachableAmount coins res" "0\<le>res" "res\<le>amount" "NoReachableAbove coins amount res"
  shows "MaxReachableAmount coins amount res"
proof -
  have B: "v\<le>res" if "ReachableAmount coins v" "0\<le>v" "v\<le>amount" for v
  proof (rule ccontr)
    assume "\<not>v\<le>res"
    then have "res<v" by simp
    then show False using assms(4) that unfolding NoReachableAbove_def by blast
  qed
  show ?thesis using assms(1,2,3) B unfolding MaxReachableAmount_def
    MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    by (intro exI[where x=res]) auto
qed

lemma ReachableAmount_nil_inv:
  assumes "ReachableAmount [] v" shows "v=0"
  by (rule ReachableAmount_ind[OF _ _ assms]) auto

lemma DpPrefixZeroed_snoc_zero:
  assumes J: "0<j" and OLD: "DpPrefixZeroed dp j" and LEN: "Zlength (dp@[0])=j+1"
  shows "DpPrefixZeroed (dp@[0]) (j+1)"
proof -
  have L: "Zlength dp=j" using LEN by simp
  have N: "nat j=length dp" using L J by simp
  have FIRST: "Znth 0 (dp@[0]) 0=1"
    using OLD J L unfolding DpPrefixZeroed_def Znth_def by (cases dp) auto
  have T: "sublist 1 (j+1) (dp@[0]) = sublist 1 j dp @ [0]"
    using J N by (simp add: sublist_def nat_add_distrib drop_append)
  show ?thesis using OLD FIRST unfolding DpPrefixZeroed_def T by simp
qed

lemma DpPrefixZeroed_to_DpReachableTable_nil:
  assumes HI: "0<hi" and LEN: "Zlength dp=hi" and Z: "DpPrefixZeroed dp hi"
  shows "DpReachableTable [] dp hi"
proof -
  have N: "nat hi=length dp" using LEN HI by simp
  have ALL: "list_all ((=) 0) (drop 1 dp)" using Z N unfolding DpPrefixZeroed_def sublist_def by simp
  have AT: "Znth k dp 0=0" if K: "1\<le>k" "k<hi" for k
  proof -
    have B: "nat k<length dp" "1\<le>nat k" using K LEN by simp_all
    have M: "nat k-1 < length (drop 1 dp)" using B by simp
    have E: "drop 1 dp ! (nat k-1) = dp ! nat k" using B by simp
    have "dp ! nat k \<in> set (drop 1 dp)" using nth_mem[OF M] E by simp
    then show ?thesis using ALL B unfolding list_all_iff Znth_def by auto
  qed
  have BOOL: "list_all (\<lambda>flag. flag=0 \<or> flag=1) dp"
    using Z ALL unfolding DpPrefixZeroed_def Znth_def by (cases dp) (auto simp: list_all_iff)
  have EQ: "Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount [] k" if "0\<le>k \<and> k<hi" for k
    using that Z AT[of k] ReachableAmount_nil_inv[of k] ReachableAmount_zero[of "[]"]
    unfolding DpPrefixZeroed_def by (cases "k=0") auto
  show ?thesis using BOOL EQ unfolding DpReachableTable_def by blast
qed

lemma ReachableAmount_nonneg:
  assumes "ReachableAmount coins v" shows "0\<le>v"
  by (rule ReachableAmount_ind[OF _ _ assms]) auto

lemma ReachableAmount_mono_incl:
  assumes INCL: "\<And>c. c\<in>set coins1 \<Longrightarrow> c\<in>set coins2" and R: "ReachableAmount coins1 v"
  shows "ReachableAmount coins2 v"
  by (rule ReachableAmount_ind[OF _ _ R]) (auto intro: ReachableAmount_zero ReachableAmount_add INCL)

lemma ReachableAmount_app_single_below:
  assumes C: "0<coin" and K: "0\<le>k \<and> k<coin"
  shows "ReachableAmount (coins@[coin]) k \<longleftrightarrow> ReachableAmount coins k"
proof
  assume R: "ReachableAmount (coins@[coin]) k"
  have "k<coin \<longrightarrow> ReachableAmount coins k"
  proof (rule ReachableAmount_ind[OF _ _ R])
    show "0<coin \<longrightarrow> ReachableAmount coins 0" using ReachableAmount_zero by blast
    fix v c assume V: "ReachableAmount (coins@[coin]) v"
      and IH: "v<coin \<longrightarrow> ReachableAmount coins v" and MEM: "c\<in>set (coins@[coin])" and POS: "0<c"
    show "v+c<coin \<longrightarrow> ReachableAmount coins (v+c)"
    proof
      assume B: "v+c<coin"
      have NON: "0\<le>v" by (rule ReachableAmount_nonneg[OF V])
      have CM: "c\<in>set coins" using MEM NON B by auto
      have VR: "ReachableAmount coins v" using IH B POS by auto
      show "ReachableAmount coins (v+c)" by (rule ReachableAmount_add[OF VR CM POS])
    qed
  qed
  then show "ReachableAmount coins k" using K by blast
next
  assume R: "ReachableAmount coins k"
  show "ReachableAmount (coins@[coin]) k" by (rule ReachableAmount_mono_incl[OF _ R]) auto
qed

lemma DpCoinInnerProgress_replace_current:
  assumes C: "0<coin" and CJ: "coin\<le>j" and LEN: "amount+1\<le>Zlength dp"
    and NZ: "Znth (j-coin) dp 0\<noteq>0" and JA: "j\<le>amount"
    and OLD: "DpCoinInnerProgress prev coin dp j amount"
  shows "DpCoinInnerProgress prev coin (replace_Znth j 1 dp) (j+1) amount"
proof -
  have JB: "0\<le>j" "j<Zlength dp" using C CJ LEN JA by linarith+
  have B: "list_all (\<lambda>flag. flag=0 \<or> flag=1) dp"
    and BEFORE: "\<forall>k. 0\<le>k \<and> k<j \<longrightarrow> (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount (prev@[coin]) k)"
    and AFTER: "\<forall>k. j\<le>k \<and> k<amount+1 \<longrightarrow> (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount prev k)"
    using OLD unfolding DpCoinInnerProgress_def by blast+
  have R: "ReachableAmount (prev@[coin]) (j-coin)" using BEFORE NZ C CJ by auto
  have RJ: "ReachableAmount (prev@[coin]) j"
    using ReachableAmount_add[OF R, of coin] C by simp
  have BOOL: "list_all (\<lambda>flag. flag=0 \<or> flag=1) (replace_Znth j 1 dp)"
    using B set_update_subset_insert[of dp "nat j" 1]
    unfolding replace_Znth_def replace_nth_def list_all_iff by blast
  have SAME: "Znth j (replace_Znth j 1 dp) 0=1" by (rule Znth_replace_Znth_Same[OF JB])
  have DIFF: "Znth k (replace_Znth j 1 dp) 0=Znth k dp 0"
    if "0\<le>k" "k<amount+1" "j\<noteq>k" for k
    by (rule Znth_replace_Znth_Diff[OF JB that(1) _ that(3)]) (use that LEN in linarith)
  have FIRST: "Znth k (replace_Znth j 1 dp) 0\<noteq>0 \<longleftrightarrow> ReachableAmount (prev@[coin]) k"
    if "0\<le>k \<and> k<j+1" for k
  proof (cases "k=j")
    case True then show ?thesis using SAME RJ by simp
  next
    case False
    have K: "0\<le>k" "k<j" "k<amount+1" using that False JA by linarith+
    have E: "Znth k (replace_Znth j 1 dp) 0=Znth k dp 0"
      by (rule DIFF[OF K(1,3)]) (use False in simp)
    show ?thesis unfolding E using BEFORE K by blast
  qed
  have LAST: "Znth k (replace_Znth j 1 dp) 0\<noteq>0 \<longleftrightarrow> ReachableAmount prev k"
    if "j+1\<le>k \<and> k<amount+1" for k
  proof -
    have K: "0\<le>k" "k<amount+1" "j\<noteq>k" "j\<le>k" using that JB by linarith+
    show ?thesis unfolding DIFF[OF K(1,2,3)] using AFTER K by blast
  qed
  show ?thesis using BOOL FIRST LAST unfolding DpCoinInnerProgress_def by blast
qed

lemma ReachableAmount_app_l:
  assumes "ReachableAmount coins v" shows "ReachableAmount (coins@extra) v"
  by (rule ReachableAmount_mono_incl[OF _ assms]) auto

lemma ReachableAmount_app_single_inv:
  assumes C: "0<coin" and R: "ReachableAmount (prev@[coin]) v"
  shows "ReachableAmount prev v \<or> (coin\<le>v \<and> ReachableAmount (prev@[coin]) (v-coin))"
proof (rule ReachableAmount_ind[OF _ _ R])
  show "ReachableAmount prev 0 \<or> (coin\<le>0 \<and> ReachableAmount (prev@[coin]) (0-coin))"
    using ReachableAmount_zero by blast
  fix v c assume V: "ReachableAmount (prev@[coin]) v"
    and IH: "ReachableAmount prev v \<or> (coin\<le>v \<and> ReachableAmount (prev@[coin]) (v-coin))"
    and MEM: "c\<in>set (prev@[coin])" and POS: "0<c"
  show "ReachableAmount prev (v+c) \<or> (coin\<le>v+c \<and> ReachableAmount (prev@[coin]) (v+c-coin))"
  proof (cases "c=coin")
    case True
    have "0\<le>v" by (rule ReachableAmount_nonneg[OF V])
    then show ?thesis using V True by auto
  next
    case False
    have CM: "c\<in>set prev" using MEM False by simp
    show ?thesis using IH
    proof
      assume P: "ReachableAmount prev v"
      show ?thesis using ReachableAmount_add[OF P CM POS] by blast
    next
      assume P: "coin\<le>v \<and> ReachableAmount (prev@[coin]) (v-coin)"
      have "ReachableAmount (prev@[coin]) ((v-coin)+c)"
        by (rule ReachableAmount_add[OF _ MEM POS]) (use P in blast)
      then show ?thesis using P POS by (simp add: algebra_simps)
    qed
  qed
qed

lemma ReachableAmount_app_single_lt:
  assumes "0<coin" "v<coin" "ReachableAmount (prev@[coin]) v"
  shows "ReachableAmount prev v"
  using ReachableAmount_app_single_inv[OF assms(1,3)] assms(2) by auto

lemma sublist_0_succ_app:
  fixes d :: 'a
  assumes "0\<le>i \<and> i<Zlength l"
  shows "sublist 0 (i+1) l = sublist 0 i l @ [Znth i l d]"
proof -
  have I: "0\<le>i" "i<Zlength l" using assms by auto
  have B: "nat i<length l" using I by simp
  show ?thesis using I B
    by (simp add: sublist_def Znth_def nat_add_distrib take_Suc_conv_app_nth)
qed

end
