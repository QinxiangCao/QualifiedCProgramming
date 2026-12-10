theory house_robber_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin_Interface"
begin

definition NonAdjacentIndexList :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "NonAdjacentIndexList limit picks \<longleftrightarrow> 0 \<le> limit \<and> distinct picks \<and>
    list_all (\<lambda>i. 0 \<le> i \<and> i < limit) picks \<and>
    (\<forall>i j. i \<in> set picks \<longrightarrow> j \<in> set picks \<longrightarrow> i \<noteq> j \<longrightarrow> 2 \<le> abs (i-j))"

definition RobPlanValue :: "int list \<Rightarrow> int list \<Rightarrow> int" where
  "RobPlanValue l picks = ListLib.sum (map (\<lambda>i. Znth i l 0) picks)"

definition RobPrefixValue :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "RobPrefixValue l len amount \<longleftrightarrow> (\<exists>picks.
    (0 \<le> len \<and> len \<le> Zlength l) \<and> NonAdjacentIndexList len picks \<and> amount = RobPlanValue l picks)"

definition RobPrefixOpt :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "RobPrefixOpt l len answer \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) (RobPrefixValue l len) (\<lambda>amount. amount) answer"

definition HouseRobberAnswer :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "HouseRobberAnswer l answer \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) (RobPrefixValue l (Zlength l)) (\<lambda>amount. amount) answer"

definition HouseRobberDPState :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "HouseRobberDPState l i prev2 prev1 \<longleftrightarrow> RobPrefixOpt l i prev1 \<and>
    ((i = 0 \<and> prev2 = 0) \<or> (0 < i \<and> RobPrefixOpt l (i-1) prev2))"

lemma RobPrefixOpt_zero: "RobPrefixOpt l 0 0"
proof -
  have E: "RobPrefixValue l 0 0"
    unfolding RobPrefixValue_def NonAdjacentIndexList_def RobPlanValue_def ListLib.sum_def Zlength_def
    by (rule exI[where x="[]"]) simp
  have V: "RobPrefixValue l 0 v \<Longrightarrow> v=0" for v
  proof -
    assume "RobPrefixValue l 0 v"
    then obtain p where P: "list_all (\<lambda>i. 0 \<le> i \<and> i<0) p" "v=RobPlanValue l p"
      unfolding RobPrefixValue_def NonAdjacentIndexList_def by blast
    have "p=[]" using P(1) by (cases p) auto
    then show "v=0" using P(2) unfolding RobPlanValue_def ListLib.sum_def by simp
  qed
  show ?thesis unfolding RobPrefixOpt_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    using E V by (auto intro!: exI[where x=0])
qed

lemma rob_prefix_opt_elim:
  "RobPrefixOpt l len answer \<Longrightarrow> RobPrefixValue l len answer \<and>
    (\<forall>amount. RobPrefixValue l len amount \<longrightarrow> amount \<le> answer)"
  unfolding RobPrefixOpt_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def by auto

lemma rob_prefix_opt_intro:
  "RobPrefixValue l len answer \<Longrightarrow>
    (\<forall>amount. RobPrefixValue l len amount \<longrightarrow> amount \<le> answer) \<Longrightarrow> RobPrefixOpt l len answer"
  unfolding RobPrefixOpt_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def by auto

lemma rob_plan_value_nonneg_bound:
  assumes R: "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
    and P: "list_all (\<lambda>i. 0 \<le> i \<and> i<n) picks"
  shows "0 \<le> RobPlanValue l picks \<and> RobPlanValue l picks \<le> 10000 * int (length picks)"
  using P
proof (induction picks)
  case Nil show ?case by (simp add: RobPlanValue_def ListLib.sum_def)
next
  case (Cons x xs)
  have X: "0 \<le> Znth x l 0 \<and> Znth x l 0 \<le> 10000" using R Cons.prems by simp
  have I: "0 \<le> RobPlanValue l xs \<and> RobPlanValue l xs \<le> 10000 * int (length xs)"
    using Cons.IH Cons.prems by simp
  show ?case using X I by (simp add: RobPlanValue_def ListLib.sum_def; linarith)
qed

lemma NoDup_remove_Z: "distinct (p::int list) \<Longrightarrow> distinct (removeAll x p)"
  by (rule distinct_removeAll)

lemma NoDup_map_Z_to_nat:
  assumes P: "list_all (\<lambda>i::int. 0 \<le> i) picks" and D: "distinct picks"
  shows "distinct (map nat picks)"
  using P D unfolding distinct_map list_all_iff inj_on_def by (auto simp: nat_eq_iff)

lemma NoDup_range_length:
  assumes N: "0 \<le> limit" and D: "distinct picks"
    and P: "list_all (\<lambda>i::int. 0 \<le> i \<and> i<limit) picks"
  shows "int (length picks) \<le> limit"
proof -
  have S: "set picks \<subseteq> {0..<limit}" using P by (auto simp: list_all_iff)
  have "card (set picks) \<le> card {0..<limit}" by (rule card_mono[OF _ S]) simp
  then have "length picks \<le> nat limit" using D by (simp add: distinct_card)
  then show ?thesis using N by linarith
qed

lemma rob_prefix_value_bound_by_len:
  assumes L: "len \<le> n"
    and R: "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
    and V: "RobPrefixValue l len amount"
  shows "0 \<le> amount \<and> amount \<le> 10000 * len"
proof -
  obtain p where P: "0 \<le> len" "NonAdjacentIndexList len p" "amount=RobPlanValue l p"
    using V unfolding RobPrefixValue_def by blast
  have D: "distinct p" and B: "list_all (\<lambda>i. 0 \<le> i \<and> i<len) p"
    using P(2) unfolding NonAdjacentIndexList_def by auto
  have BN: "list_all (\<lambda>i. 0 \<le> i \<and> i<n) p" using B L by (auto simp: list_all_iff)
  have A: "0 \<le> RobPlanValue l p \<and> RobPlanValue l p \<le> 10000 * int (length p)"
    by (rule rob_plan_value_nonneg_bound[OF R BN])
  have "int (length p) \<le> len" by (rule NoDup_range_length[OF P(1) D B])
  then show ?thesis using A P(3) by linarith
qed

lemma rob_prefix_opt_bound_by_len:
  "len \<le> n \<Longrightarrow>
   (\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000) \<Longrightarrow>
   RobPrefixOpt l len amount \<Longrightarrow> 0 \<le> amount \<and> amount \<le> 10000 * len"
  using rob_prefix_value_bound_by_len rob_prefix_opt_elim by blast

lemma nonadj_drop_last_notin:
  "0 \<le> limit \<Longrightarrow> NonAdjacentIndexList (limit+1) picks \<Longrightarrow>
   limit \<notin> set picks \<Longrightarrow> NonAdjacentIndexList limit picks"
  unfolding NonAdjacentIndexList_def list_all_iff by (auto; fastforce)

lemma nonadj_single_zero: "NonAdjacentIndexList 1 [0]"
  unfolding NonAdjacentIndexList_def by simp

lemma nonadj_cons_current:
  assumes I: "0<i" and P: "NonAdjacentIndexList (i-1) picks"
  shows "NonAdjacentIndexList (i+1) (i#picks)"
proof -
  have B: "\<And>x. x \<in> set picks \<Longrightarrow> 0 \<le> x \<and> x<i-1"
    using P unfolding NonAdjacentIndexList_def list_all_iff by blast
  have D: "\<And>a b. a \<in> set picks \<Longrightarrow> b \<in> set picks \<Longrightarrow> a\<noteq>b \<Longrightarrow> 2 \<le> abs(a-b)"
    using P unfolding NonAdjacentIndexList_def by blast
  have NI: "i \<notin> set picks" using B by fastforce
  have L: "\<forall>x\<in>set picks. 0 \<le> x \<and> x<i+1" using B by fastforce
  have F: "\<forall>x\<in>set picks. 2 \<le> abs(i-x) \<and> 2 \<le> abs(x-i)"
  proof (intro ballI)
    fix x assume X: "x \<in> set picks"
    have "2 \<le> i-x" using B[OF X] by linarith
    then have "2 \<le> abs(i-x)" using abs_ge_self[of "i-x"] by linarith
    then show "2 \<le> abs(i-x) \<and> 2 \<le> abs(x-i)" by (simp add: abs_minus_commute)
  qed
  show ?thesis using I P NI L F
    unfolding NonAdjacentIndexList_def list_all_iff by auto
qed

lemma nonadj_remove_current:
  assumes I: "0<i" and IN: "i \<in> set picks" and P: "NonAdjacentIndexList (i+1) picks"
  shows "NonAdjacentIndexList (i-1) (removeAll i picks)"
proof -
  have B: "\<And>x. x \<in> set picks \<Longrightarrow> 0 \<le> x \<and> x<i+1"
    using P unfolding NonAdjacentIndexList_def list_all_iff by blast
  have D: "\<And>x. x \<in> set picks \<Longrightarrow> x\<noteq>i \<Longrightarrow> 2 \<le> abs(i-x)"
    using P IN unfolding NonAdjacentIndexList_def by blast
  have R: "\<And>x. x \<in> set (removeAll i picks) \<Longrightarrow> 0 \<le> x \<and> x<i-1"
  proof -
    fix x assume "x \<in> set (removeAll i picks)"
    then have X: "x \<in> set picks" "x\<noteq>i" by auto
    have XI: "x \<le> i" using B[OF X(1)] by linarith
    have A: "abs(i-x)=i-x" using XI by simp
    show "0 \<le> x \<and> x<i-1" using B[OF X(1)] D[OF X] A by linarith
  qed
  show ?thesis using I P R unfolding NonAdjacentIndexList_def list_all_iff
    by (auto intro: distinct_removeAll)
qed

lemma remove_zero_range_one_nil:
  "list_all (\<lambda>x::int. 0 \<le> x \<and> x<1) picks \<Longrightarrow> removeAll 0 picks=[]"
  by (induction picks) auto

lemma rob_plan_value_remove:
  "distinct picks \<Longrightarrow> x \<in> set picks \<Longrightarrow>
    RobPlanValue l picks = Znth x l 0 + RobPlanValue l (removeAll x picks)"
  by (induction picks) (auto simp: RobPlanValue_def ListLib.sum_def removeAll_id algebra_simps)

lemma rob_prefix_step_take:
  assumes I: "0 \<le> i \<and> i<Zlength l" and S: "HouseRobberDPState l i prev2 prev1"
    and T: "prev1 < prev2 + Znth i l 0"
  shows "RobPrefixOpt l (i+1) (prev2 + Znth i l 0)"
proof -
  have C: "RobPrefixOpt l i prev1" and P: "(i=0 \<and> prev2=0) \<or> (0<i \<and> RobPrefixOpt l (i-1) prev2)"
    using S unfolding HouseRobberDPState_def by auto
  have I0: "0 \<le> i" using I by simp
  have VALUE: "RobPrefixValue l (i+1) (prev2 + Znth i l 0)"
  proof (cases "i=0")
    case True
    then have P0: "prev2=0" using P by auto
    have B0: "0 \<le> i+1 \<and> i+1 \<le> Zlength l" using I True by linarith
    have A0: "NonAdjacentIndexList (i+1) [0]" using True nonadj_single_zero by simp
    have E0: "prev2 + Znth i l 0 = RobPlanValue l [0]"
      using P0 True by (simp add: RobPlanValue_def ListLib.sum_def)
    show ?thesis unfolding RobPrefixValue_def
      by (rule exI[where x="[0]"]) (use B0 A0 E0 in blast)
  next
    case False
    have IP: "0<i" and O: "RobPrefixOpt l (i-1) prev2" using I P False by auto
    obtain p where V: "NonAdjacentIndexList (i-1) p" "prev2=RobPlanValue l p"
      using rob_prefix_opt_elim[OF O] unfolding RobPrefixValue_def by blast
    have A: "NonAdjacentIndexList (i+1) (i#p)" by (rule nonadj_cons_current[OF IP V(1)])
    show ?thesis unfolding RobPrefixValue_def
      by (intro exI[where x="i#p"]) (use I A V in \<open>auto simp: RobPlanValue_def ListLib.sum_def; linarith\<close>)
  qed
  have MAX: "RobPrefixValue l (i+1) v \<Longrightarrow> v \<le> prev2 + Znth i l 0" for v
  proof -
    assume "RobPrefixValue l (i+1) v"
    then obtain p where V: "NonAdjacentIndexList (i+1) p" "v=RobPlanValue l p"
      unfolding RobPrefixValue_def by blast
    show ?thesis
    proof (cases "i \<in> set p")
      case False
      have N: "NonAdjacentIndexList i p" by (rule nonadj_drop_last_notin[OF I0 V(1) False])
      have R: "RobPrefixValue l i v" unfolding RobPrefixValue_def using I N V
        by (intro exI[where x=p]) auto
      have "v \<le> prev1" using rob_prefix_opt_elim[OF C] R by blast
      then show ?thesis using T by linarith
    next
      case True
      have ND: "distinct p" using V(1) unfolding NonAdjacentIndexList_def by blast
      have EQ: "v=Znth i l 0 + RobPlanValue l (removeAll i p)"
        using V(2) rob_plan_value_remove[OF ND True] by simp
      show ?thesis
      proof (cases "i=0")
        case True
        have PP: "prev2=0" using P True by auto
        have B0: "list_all (\<lambda>x. 0 \<le> x \<and> x<1) p"
          using V(1) True unfolding NonAdjacentIndexList_def by simp
        have "removeAll i p=[]" using remove_zero_range_one_nil[OF B0] True by simp
        then show ?thesis using EQ PP by (simp add: RobPlanValue_def ListLib.sum_def)
      next
        case False
        have IP: "0<i" and O: "RobPrefixOpt l (i-1) prev2" using I P False by auto
        have NA: "NonAdjacentIndexList (i-1) (removeAll i p)"
          by (rule nonadj_remove_current[OF IP True V(1)])
        have R: "RobPrefixValue l (i-1) (RobPlanValue l (removeAll i p))"
          unfolding RobPrefixValue_def by (intro exI[where x="removeAll i p"]) (use I IP NA in auto)
        have "RobPlanValue l (removeAll i p) \<le> prev2" using rob_prefix_opt_elim[OF O] R by blast
        then show ?thesis using EQ by linarith
      qed
    qed
  qed
  show ?thesis by (rule rob_prefix_opt_intro[OF VALUE]) (use MAX in blast)
qed

lemma house_robber_dp_step_take:
  "Zlength l=n \<Longrightarrow> 0 \<le> i \<Longrightarrow> i<n \<Longrightarrow> HouseRobberDPState l i prev2 prev1 \<Longrightarrow>
   prev2 + Znth i l 0 > prev1 \<Longrightarrow> HouseRobberDPState l (i+1) prev1 (prev2 + Znth i l 0)"
  using rob_prefix_step_take unfolding HouseRobberDPState_def by (auto; linarith)

lemma house_robber_take_value_bound:
  assumes L: "Zlength l=n" and N: "n \<le> 100000"
    and R: "\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
    and I: "0 \<le> i" "i<n" and S: "HouseRobberDPState l i prev2 prev1"
  shows "prev2 + Znth i l 0 \<le> 1000000000"
proof -
  have X: "Znth i l 0 \<le> 10000" using R I by simp
  have P: "(i=0 \<and> prev2=0) \<or> (0<i \<and> RobPrefixOpt l (i-1) prev2)"
    using S unfolding HouseRobberDPState_def by blast
  show ?thesis
  proof (cases "i=0")
    case True then show ?thesis using P X by (auto; linarith)
  next
    case False
    have O: "RobPrefixOpt l (i-1) prev2" using P False by auto
    have B: "0 \<le> prev2 \<and> prev2 \<le> 10000*(i-1)"
      by (rule rob_prefix_opt_bound_by_len[OF _ R O]) (use I in linarith)
    have BI: "prev2 + Znth i l 0 \<le> 10000*i" using B X by (simp add: algebra_simps; linarith)
    have IN: "i \<le> 100000" using I N by linarith
    have MUL: "10000*i \<le> (1000000000::int)"
      using mult_left_mono[OF IN, of "10000::int"] by simp
    show ?thesis using BI MUL by linarith
  qed
qed

lemma NonAdjacentIndexList_extend:
  "limit1 \<le> limit2 \<Longrightarrow> NonAdjacentIndexList limit1 picks \<Longrightarrow> NonAdjacentIndexList limit2 picks"
  unfolding NonAdjacentIndexList_def list_all_iff by (auto; fastforce)

lemma RobPrefixValue_extend:
  assumes L: "len<Zlength l" and V: "RobPrefixValue l len amount"
  shows "RobPrefixValue l (len+1) amount"
proof -
  obtain p where P: "0 \<le> len" "NonAdjacentIndexList len p" "amount=RobPlanValue l p"
    using V unfolding RobPrefixValue_def by blast
  have A: "NonAdjacentIndexList (len+1) p"
    by (rule NonAdjacentIndexList_extend[OF _ P(2)]) simp
  have B: "0 \<le> len+1 \<and> len+1 \<le> Zlength l" using L P(1) by linarith
  show ?thesis unfolding RobPrefixValue_def
    by (rule exI[where x=p]) (use B A P(3) in blast)
qed

lemma NonAdjacentIndexList_drop_last_notin:
  "0 \<le> i \<Longrightarrow> NonAdjacentIndexList (i+1) picks \<Longrightarrow> i \<notin> set picks \<Longrightarrow>
   NonAdjacentIndexList i picks"
  by (rule nonadj_drop_last_notin)

lemma NonAdjacentIndexList_remove_current:
  "0<i \<Longrightarrow> NonAdjacentIndexList (i+1) picks \<Longrightarrow> i \<in> set picks \<Longrightarrow>
   NonAdjacentIndexList (i-1) (removeAll i picks)"
  by (rule nonadj_remove_current; assumption)

lemma RobPlanValue_remove_in:
  "distinct picks \<Longrightarrow> i \<in> set picks \<Longrightarrow>
   RobPlanValue l picks = Znth i l 0 + RobPlanValue l (removeAll i picks)"
  by (rule rob_plan_value_remove)

lemma RobPlanValue_limit_one_in:
  assumes P: "NonAdjacentIndexList 1 picks" and IN: "0 \<in> set picks"
  shows "RobPlanValue l picks = Znth 0 l 0"
proof -
  have D: "distinct picks" and B: "list_all (\<lambda>x. 0 \<le> x \<and> x<1) picks"
    using P unfolding NonAdjacentIndexList_def by auto
  have "removeAll 0 picks=[]" by (rule remove_zero_range_one_nil[OF B])
  then show ?thesis using rob_plan_value_remove[OF D IN, of l]
    by (simp add: RobPlanValue_def ListLib.sum_def)
qed

lemma RobPrefixValue_remove_current:
  assumes I: "0<i" and L: "i+1 \<le> Zlength l" and P: "NonAdjacentIndexList (i+1) picks"
    and IN: "i \<in> set picks"
  shows "RobPrefixValue l (i-1) (RobPlanValue l (removeAll i picks))"
proof -
  have A: "NonAdjacentIndexList (i-1) (removeAll i picks)"
    by (rule NonAdjacentIndexList_remove_current[OF I P IN])
  have B: "0 \<le> i-1 \<and> i-1 \<le> Zlength l" using I L by linarith
  show ?thesis unfolding RobPrefixValue_def
    by (rule exI[where x="removeAll i picks"]) (use A B in blast)
qed

lemma RobPrefixOpt_step_skip:
  assumes C: "RobPrefixOpt l i prev1"
    and P: "(i=0 \<and> prev2=0) \<or> (0<i \<and> RobPrefixOpt l (i-1) prev2)"
    and S: "prev2 + Znth i l 0 \<le> prev1" and L: "i+1 \<le> Zlength l"
  shows "RobPrefixOpt l (i+1) prev1"
proof -
  have V: "RobPrefixValue l i prev1" and M: "\<forall>v. RobPrefixValue l i v \<longrightarrow> v \<le> prev1"
    using rob_prefix_opt_elim[OF C] by auto
  have I: "0 \<le> i" using V unfolding RobPrefixValue_def by blast
  have W: "RobPrefixValue l (i+1) prev1" by (rule RobPrefixValue_extend[OF _ V]) (use L in linarith)
  have MAX: "RobPrefixValue l (i+1) v \<Longrightarrow> v \<le> prev1" for v
  proof -
    assume "RobPrefixValue l (i+1) v"
    then obtain p where NA: "NonAdjacentIndexList (i+1) p" and EQ: "v=RobPlanValue l p"
      unfolding RobPrefixValue_def by blast
    show ?thesis
    proof (cases "i \<in> set p")
      case False
      have A: "NonAdjacentIndexList i p" by (rule nonadj_drop_last_notin[OF I NA False])
      have "RobPrefixValue l i v" unfolding RobPrefixValue_def
        by (intro exI[where x=p]) (use I L A EQ in auto)
      then show ?thesis using M by blast
    next
      case True
      show ?thesis
      proof (cases "i=0")
        case True
        have "prev2=0" using True P by auto
        moreover have "v=Znth i l 0" using RobPlanValue_limit_one_in[of p l] NA True \<open>i \<in> set p\<close> EQ by simp
        ultimately show ?thesis using S by linarith
      next
        case False
        have IP: "0<i" and O: "RobPrefixOpt l (i-1) prev2" using P False by auto
        have R: "RobPrefixValue l (i-1) (RobPlanValue l (removeAll i p))"
          by (rule RobPrefixValue_remove_current[OF IP L NA True])
        have B: "RobPlanValue l (removeAll i p) \<le> prev2" using rob_prefix_opt_elim[OF O] R by blast
        have D: "distinct p" using NA unfolding NonAdjacentIndexList_def by blast
        have E: "v=Znth i l 0 + RobPlanValue l (removeAll i p)"
          using EQ RobPlanValue_remove_in[OF D True, of l] by simp
        show ?thesis using E B S by linarith
      qed
    qed
  qed
  show ?thesis by (rule rob_prefix_opt_intro[OF W]) (use MAX in blast)
qed

lemma HouseRobberDPState_skip_step:
  "HouseRobberDPState l i prev2 prev1 \<Longrightarrow> prev2 + Znth i l 0 \<le> prev1 \<Longrightarrow>
   i+1 \<le> Zlength l \<Longrightarrow> HouseRobberDPState l (i+1) prev1 prev1"
  using RobPrefixOpt_step_skip unfolding HouseRobberDPState_def by (auto; linarith)

end
