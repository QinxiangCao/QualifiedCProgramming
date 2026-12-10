theory max_sum_increasing_sequence_proof_manual
  imports max_sum_increasing_sequence_goal max_sum_increasing_sequence_proof_auto

  max_sum_increasing_sequence_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: max_sum_increasing_sequence_goal.max_sum_increasing_sequence_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_maxSumIncreasingSequence_safety_wit_6_split_goal_1: "vc.maxSumIncreasingSequence_safety_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l p n d i j a
  proof -
    have J: "0 \<le> j \<and> j < i+1" using H(2,8) by linarith
    have D: "Znth j d 0 \<le> (j+1)*10000" using H(14)[rule_format, OF J] by simp
    have I: "0 \<le> i \<and> i < Zlength l" using H(5,6,7) by linarith
    have L: "Znth i l 0 \<le> 10000" using iffD1[OF Forall_Znth H(17), rule_format, OF I] by simp
    have JI: "j+1 \<le> 100000" using H(2,4,7) by linarith
    have M0: "(j+1)*10000 \<le> (100000::int)*10000"
      by (rule mult_right_mono[OF JI]; simp)
    have M: "(j+1)*10000 \<le> (1000000000::int)" using M0 by simp
    have C: "Znth j d 0+Znth i l 0 \<le> 1000010000" using D L M by linarith
    have B: "Znth j d 0+Znth i l 0 \<le> IntLib.INT_MAX" using C by (simp; linarith)
    show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_maxSumIncreasingSequence_safety_wit_6_split_goal_2: "vc.maxSumIncreasingSequence_safety_wit_6_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l p n d i j a
  proof -
    have J: "0 \<le> j \<and> j < i+1" using H(2,8) by linarith
    have D: "1 \<le> Znth j d 0" using H(14)[rule_format, OF J] by simp
    have I: "0 \<le> i \<and> i < Zlength l" using H(5,6,7) by linarith
    have L: "1 \<le> Znth i l 0" using iffD1[OF Forall_Znth H(16), rule_format, OF I] by simp
    have B: "IntLib.INT_MIN \<le> Znth j d 0+Znth i l 0" using D L by (simp; linarith)
    show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_2_split_goal_1: "vc.maxSumIncreasingSequence_entail_wit_2_split_goal_1"
  proof (intro allI impI)
  fix l n d i ans
  assume H: "i<n" "1\<le>n" "n\<le>100000" "Zlength l=n" "1\<le>i" "i\<le>n"
    "1\<le>ans" "ans\<le>i*10000" "Zlength d=i"
    "\<forall>k. 0\<le>k \<and> k<i \<longrightarrow> 1\<le>Znth k d 0 \<and> Znth k d 0\<le>(k+1)*10000"
    "MSISDPTablePrefix l d i" "MSISBestSoFar l i ans"
    "list_all ((\<le>) 1) l" "list_all ((\<ge>) 10000) l"
  have I: "1\<le>i \<and> i<Zlength l" using H(1,4,5) by auto
  have T: "MSISDPTablePrefixFacts l d i"
    by (rule msis_table_facts[OF _ H(9,10,11)]; use I in auto)
  have NB: "nat i < length l" using I by auto
  have N: "Znth i l 0 \<in> set l"
    using NB by (simp add: Positional.Znth_def)
  have B: "1\<le>Znth i l 0 \<and> Znth i l 0\<le>10000"
    using H(13,14) N by (auto simp: list_all_iff)
  show "MSISInnerProgress l (d@[Znth i l 0]) i 0"
    by (rule msis_inner_pure[OF msis_inner_progress_zero__initialization[OF T I B]])
qed

lemma proof_of_maxSumIncreasingSequence_entail_wit_2_split_goal_2: "vc.maxSumIncreasingSequence_entail_wit_2_split_goal_2"
  proof (intro allI impI)
  fix l n d i ans k
  assume H: "i<n" "1\<le>n" "n\<le>100000" "Zlength l=n" "1\<le>i" "i\<le>n"
    "1\<le>ans" "ans\<le>i*10000" "Zlength d=i"
    "\<forall>k. 0\<le>k \<and> k<i \<longrightarrow> 1\<le>Znth k d 0 \<and> Znth k d 0\<le>(k+1)*10000"
    "MSISDPTablePrefix l d i" "MSISBestSoFar l i ans"
    "list_all ((\<le>) 1) l" "list_all ((\<ge>) 10000) l" "0\<le>k \<and> k<i+1"
  show "1\<le>Znth k (d@[Znth i l 0]) 0 \<and> Znth k (d@[Znth i l 0]) 0\<le>(k+1)*10000"
  proof (cases "k<i")
    case True
    have K: "0\<le>k \<and> k<Zlength d" using H(9,15) True by auto
    have B: "1\<le>Znth k d 0 \<and> Znth k d 0\<le>(k+1)*10000"
      using H(10) H(15) True by blast
    show ?thesis using B by (simp only: msis_znth_app_singleton_old__outer_transitions[OF K])
  next
    case False
    have K: "k=i" using False H(15) by linarith
    have NB: "nat i < length l" using H(1,4,5) by auto
    have N: "Znth i l 0 \<in> set l"
      using NB by (simp add: Positional.Znth_def)
    have B: "1\<le>Znth i l 0 \<and> Znth i l 0\<le>10000"
      using H(13,14) N by (auto simp: list_all_iff)
    have E: "Znth i (d@[Znth i l 0]) 0=Znth i l 0"
      using msis_znth_app_singleton_last__outer_transitions[where xs=d and x="Znth i l 0"]
      by (simp only: H(9))
    have U0: "Znth i l 0 \<le> 10000" using B by blast
    have I0: "(1::int) \<le> i+1" using H(5) by linarith
    have M: "(1::int)*10000 \<le> (i+1)*10000"
      by (rule mult_right_mono[OF I0]; simp)
    have M0: "(10000::int) \<le> (i+1)*10000" using M by simp
    have U: "Znth i l 0 \<le> (i+1)*10000" by (rule order_trans[OF U0 M0])
    show ?thesis using B U by (simp only: K E; auto)
  qed
qed

lemma proof_of_maxSumIncreasingSequence_entail_wit_2_split_goal_3: "vc.maxSumIncreasingSequence_entail_wit_2_split_goal_3"
  by simp

lemma proof_of_maxSumIncreasingSequence_entail_wit_3_2_split_goal_1: "vc.maxSumIncreasingSequence_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n d i j a
  proof -
    have I: "1 \<le> i \<and> i < Zlength l" using H(6,7,8) by linarith
    have J: "0 \<le> j \<and> j \<le> i" using H(9,10) by simp
    have F: "MSISInnerProgressFacts l d i j" by (rule msis_inner_facts[OF I J H(14) H(15) H(16)])
    have JR: "0 \<le> j \<and> j < i" using H(3,9) by simp
    have G: "Znth j d 0+Znth i l 0 \<le> Znth i d 0" using H(1) by simp
    show ?thesis by (rule msis_inner_pure[OF msis_inner_progress_skip_dominated__inner_transitions[OF F JR H(2) G]])
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_3_3_split_goal_1: "vc.maxSumIncreasingSequence_entail_wit_3_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n d i j a
  proof -
    have I: "1 \<le> i \<and> i < Zlength l" using H(5,6,7) by linarith
    have J: "0 \<le> j \<and> j \<le> i" using H(8,9) by simp
    have F: "MSISInnerProgressFacts l d i j" by (rule msis_inner_facts[OF I J H(13) H(14) H(15)])
    have JR: "0 \<le> j \<and> j < i" using H(2,8) by simp
    show ?thesis by (rule msis_inner_pure[OF msis_inner_progress_skip_nonincreasing__inner_transitions[OF F JR H(1)]])
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_4_split_goal_1: "vc.maxSumIncreasingSequence_entail_wit_4_split_goal_1"
  proof (intro allI impI)
  fix l n d i j ans
  assume H: "j\<ge>i" "1\<le>n" "n\<le>100000" "Zlength l=n" "1\<le>i" "i<n"
    "0\<le>j" "j\<le>i" "1\<le>ans" "ans\<le>i*10000" "MSISBestSoFar l i ans"
    "Zlength d=i+1"
    "\<forall>k. 0\<le>k \<and> k<i+1 \<longrightarrow> 1\<le>Znth k d 0 \<and> Znth k d 0\<le>(k+1)*10000"
    "MSISInnerProgress l d i j" "list_all ((\<le>) 1) l" "list_all ((\<ge>) 10000) l"
  have E: "j=i" using H(1,8) by linarith
  have I: "1\<le>i \<and> i<Zlength l" using H(4,5,6) by auto
  have J: "0\<le>j \<and> j\<le>i" using H(7,8) by auto
  have F: "MSISInnerProgressFacts l d i i"
    using msis_inner_facts[OF I J H(12,13,14)] E by simp
  show "MSISDPTablePrefix l d (i+1)"
    by (rule msis_table_pure[OF msis_inner_complete_dp_prefix__outer_transitions[OF F]])
qed

lemma proof_of_maxSumIncreasingSequence_entail_wit_4_split_goal_2: "(\<forall> (l::(int list)) (numsSize_pre::int) (d_2::(int list)) (ans::int) (j::int) (i::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize_pre) \<longrightarrow>
      (numsSize_pre <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize_pre) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d_2) = (i + 1)) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_2 d_2 0)) & ((Znth k_2 d_2 0) <= ((k_2 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d_2 i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d_2 0)) & ((Znth k d_2 0) <= ((k + 1) * 10000)))))))"
  by blast

lemma proof_of_maxSumIncreasingSequence_entail_wit_5_1_split_goal_1: "vc.maxSumIncreasingSequence_entail_wit_5_1_split_goal_1"
  proof (intro allI impI)
  fix l n d i ans
  assume H: "Znth (i-0) d 0 > ans" "1\<le>n" "n\<le>100000" "Zlength l=n"
    "1\<le>i" "i<n" "1\<le>ans" "ans\<le>i*10000" "MSISBestSoFar l i ans" "Zlength d=i+1"
    "\<forall>k. 0\<le>k \<and> k<i+1 \<longrightarrow> 1\<le>Znth k d 0 \<and> Znth k d 0\<le>(k+1)*10000"
    "MSISDPTablePrefix l d (i+1)" "list_all ((\<le>) 1) l" "list_all ((\<ge>) 10000) l"
  have B: "MSISBestSoFarFacts l i ans"
    using H(4,5,6,9) unfolding MSISBestSoFarFacts_def MSISBestSoFar_def by auto
  have C: "MSISEndingAt l i (Znth i d 0)"
    using H(5,12) unfolding MSISDPTablePrefix_def by (auto; presburger)
  have P: "MSISBestSoFarFacts l (i+1) (max ans (Znth i d 0))"
    by (rule msis_prefix_extend_by_ending__outer_transitions[OF B C])
  show "MSISBestSoFar l (i+1) (Znth (i-0) d 0)"
    using P H(1) unfolding MSISBestSoFarFacts_def MSISBestSoFar_def by (auto simp: max_def)
qed

lemma proof_of_maxSumIncreasingSequence_entail_wit_5_1_split_goal_2: "(\<forall> (l::(int list)) (numsSize_pre::int) (d_2::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d_2 0) > ans) \<longrightarrow>
      (1 <= numsSize_pre) \<longrightarrow>
      (numsSize_pre <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize_pre) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize_pre) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d_2) = (i + 1)) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_2 d_2 0)) & ((Znth k_2 d_2 0) <= ((k_2 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d_2 (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d_2 0)) & ((Znth k d_2 0) <= ((k + 1) * 10000)))))))"
  by blast

lemma proof_of_maxSumIncreasingSequence_entail_wit_5_2_split_goal_1: "vc.maxSumIncreasingSequence_entail_wit_5_2_split_goal_1"
  proof (intro allI impI)
  fix l n d i ans
  assume H: "Znth (i-0) d 0 \<le> ans" "1\<le>n" "n\<le>100000" "Zlength l=n"
    "1\<le>i" "i<n" "1\<le>ans" "ans\<le>i*10000" "MSISBestSoFar l i ans" "Zlength d=i+1"
    "\<forall>k. 0\<le>k \<and> k<i+1 \<longrightarrow> 1\<le>Znth k d 0 \<and> Znth k d 0\<le>(k+1)*10000"
    "MSISDPTablePrefix l d (i+1)" "list_all ((\<le>) 1) l" "list_all ((\<ge>) 10000) l"
  have B: "MSISBestSoFarFacts l i ans"
    using H(4,5,6,9) unfolding MSISBestSoFarFacts_def MSISBestSoFar_def by auto
  have C: "MSISEndingAt l i (Znth i d 0)"
    using H(5,12) unfolding MSISDPTablePrefix_def by (auto; presburger)
  have P: "MSISBestSoFarFacts l (i+1) (max ans (Znth i d 0))"
    by (rule msis_prefix_extend_by_ending__outer_transitions[OF B C])
  show "MSISBestSoFar l (i+1) ans"
    using P H(1) unfolding MSISBestSoFarFacts_def MSISBestSoFar_def by (auto simp: max_def)
qed

lemma proof_of_maxSumIncreasingSequence_entail_wit_5_2_split_goal_2: "(\<forall> (l::(int list)) (numsSize_pre::int) (d_2::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d_2 0) <= ans) \<longrightarrow>
      (1 <= numsSize_pre) \<longrightarrow>
      (numsSize_pre <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize_pre) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize_pre) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d_2) = (i + 1)) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_2 d_2 0)) & ((Znth k_2 d_2 0) <= ((k_2 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d_2 (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d_2 0)) & ((Znth k d_2 0) <= ((k + 1) * 10000)))))))"
  by blast

lemma proof_of_maxSumIncreasingSequence_entail_wit_6_split_goal_1: "vc.maxSumIncreasingSequence_entail_wit_6_split_goal_1"
  unfolding
    MSISBestSoFar_def MSISMaximum_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI) (auto)

lemma proof_of_maxSumIncreasingSequence_entail_wit_6_split_goal_spatial: "vc.maxSumIncreasingSequence_entail_wit_6_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    let ?dp = "CNotation.eval_addr_expr (RE_addr_of (LE_var ''dp''))"
    have U: "IntArray.seg ?dp 0 i d \<subseteq> IntArray.undef_seg ?dp 0 i"
      using IntArray.seg_to_undef_seg[of ?dp 0 i d]
      unfolding DerivedNamesSig.derivable1_def by blast
    have M: "DerivedNamesSig.sepcon FunAssertion.SL.join
       (IntArray.undef_seg ?dp 0 i) (IntArray.undef_seg ?dp i 100000)
       \<subseteq> IntArray.undef_full ?dp 100000"
      using IntArray.undef_seg_merge_to_undef_full[of 0 i 100000 ?dp] H
      unfolding DerivedNamesSig.derivable1_def by auto
    show ?thesis using U M
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
      by blast
  qed
  done

lemma proof_of_maxSumIncreasingSequence_safety_wit_6 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_safety_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l p n d i j a
  proof -
    note A = proof_of_maxSumIncreasingSequence_safety_wit_6_split_goal_1[THEN spec[where x=l], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=a]]
    note B = proof_of_maxSumIncreasingSequence_safety_wit_6_split_goal_2[THEN spec[where x=l], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=a]]
    note U = A[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15), THEN mp, OF H(16), THEN mp, OF H(17)]
    note L = B[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15), THEN mp, OF H(16), THEN mp, OF H(17)]
    show ?thesis using U L unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def by simp
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_1 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l p n
  proof -
    let ?v = "Znth 0 l 0"
    let ?dp = "CNotation.eval_addr_expr (RE_addr_of (LE_var ''dp''))"
    have B: "1 \<le> ?v \<and> ?v \<le> 10000"
      using H by (cases l) (auto simp: Positional.Znth0_cons)
    have L: "0 < Zlength l" using H by linarith
    have S: "MSISEndingAt l 0 ?v \<and> MSISPrefix l 1 ?v"
      by (rule msis_initial_semantics__initialization[OF L])
    have T: "MSISDPTablePrefix l [?v] 1"
      unfolding MSISDPTablePrefix_def
    proof (intro allI impI)
      fix k::int assume K: "0 \<le> k \<and> k < 1"
      have K0: "k=0" using K by linarith
      show "MSISEndingAt l k (Znth k [?v] 0)"
        using S by (simp add: K0 Positional.Znth0_cons)
    qed
    have A: "MSISBestSoFar l 1 ?v"
      using S unfolding MSISBestSoFar_def by simp
    have E: "\<forall>k::int. 0 \<le> k \<and> k<1 \<longrightarrow>
      1 \<le> Znth k [?v] 0 \<and> Znth k [?v] 0 \<le> (k+1)*10000"
    proof (intro allI impI)
      fix k::int assume K: "0 \<le> k \<and> k < 1"
      have K0: "k=0" using K by linarith
      show "1 \<le> Znth k [?v] 0 \<and> Znth k [?v] 0 \<le> (k+1)*10000"
        using B by (simp add: K0 Positional.Znth0_cons)
    qed
    have C: "store_int ?dp ?v \<subseteq> IntArray.seg ?dp 0 1 [?v]"
      using IntArray.seg_single[of ?dp 0 ?v]
      unfolding DerivedNamesSig.derivable1_def StoreIntAsElement_Internal.storeA_def
      by (auto simp: subset_iff)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[of _ "[?v]"])
      using H B T A E C
      unfolding DerivedNamesSig.sepcon_def
      by (auto; blast)
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_2 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    note S1 = proof_of_maxSumIncreasingSequence_entail_wit_2_split_goal_1
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="ans"]]
    note R1 = S1[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S2 = proof_of_maxSumIncreasingSequence_entail_wit_2_split_goal_2
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="ans"]]
    note R2 = S2[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S3 = proof_of_maxSumIncreasingSequence_entail_wit_2_split_goal_3
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="ans"]]
    note R3 = S3[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    show ?thesis using R1 R2 R3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_3_1 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_3_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l p n d i j a
  proof -
    have I: "1 \<le> i \<and> i < Zlength l" using H(6,7,8) by linarith
    have J: "0 \<le> j \<and> j \<le> i" using H(9,10) by simp
    have F: "MSISInnerProgressFacts l d i j" by (rule msis_inner_facts[OF I J H(14) H(15) H(16)])
    have JR: "0 \<le> j \<and> j < i" using H(3,9) by simp
    have RI: "0 \<le> i \<and> i < Zlength l" using I by linarith
    have LO: "1 \<le> Znth i l 0" using iffD1[OF Forall_Znth H(17), rule_format, OF RI] by simp
    have UP: "Znth i l 0 \<le> 10000" using iffD1[OF Forall_Znth H(18), rule_format, OF RI] by simp
    have LB: "1 \<le> Znth i l 0 \<and> Znth i l 0 \<le> 10000" using LO UP by simp
    have G: "Znth i d 0 < Znth j d 0+Znth i l 0" using H(1) by simp
    let ?d = "replace_Znth i (Znth j d 0+Znth i l 0) d"
    have NEW: "MSISInnerProgressFacts l ?d i (j+1)"
      by (rule replace_Znth_inner_progress_step__inner_transitions[OF F JR H(2) G LB])
    note P = msis_inner_pure[OF NEW]
    note B = msis_inner_bounds[OF NEW]
    have LEN: "Zlength ?d = i+1" using H(14) by (simp add: replace_Znth_def replace_nth_def)
    have NJ: "0 \<le> j+1 \<and> j+1 \<le> i" using JR by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="?d"])
      using H P B LEN NJ
      by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def SimpleC_Store_Operations.store_array_def swap_prefix__msis)
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_3_2 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i j a
  proof -
    note S = proof_of_maxSumIncreasingSequence_entail_wit_3_2_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=a]]
    note P = S[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15), THEN mp, OF H(16), THEN mp, OF H(17), THEN mp, OF H(18)]
    show ?thesis using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_3_3 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_3_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i j a
  proof -
    note S = proof_of_maxSumIncreasingSequence_entail_wit_3_3_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=a]]
    note P = S[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15), THEN mp, OF H(16), THEN mp, OF H(17)]
    show ?thesis using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_4 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i j ans
  proof -
    note S1 = proof_of_maxSumIncreasingSequence_entail_wit_4_split_goal_1
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="j"], THEN spec[where x="ans"]]
    note R1 = S1[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = proof_of_maxSumIncreasingSequence_entail_wit_4_split_goal_2
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="ans"], THEN spec[where x="j"], THEN spec[where x="i"]]
    note R2 = S2[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using R1 R2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_5_1 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    note S1 = proof_of_maxSumIncreasingSequence_entail_wit_5_1_split_goal_1
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="ans"]]
    note R1 = S1[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S2 = proof_of_maxSumIncreasingSequence_entail_wit_5_1_split_goal_2
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="ans"]]
    note R2 = S2[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    show ?thesis using R1 R2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_5_2 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_5_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    note S1 = proof_of_maxSumIncreasingSequence_entail_wit_5_2_split_goal_1
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="ans"]]
    note R1 = S1[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    note S2 = proof_of_maxSumIncreasingSequence_entail_wit_5_2_split_goal_2
      [THEN spec[where x="l"], THEN spec[where x="n"], THEN spec[where x="d"], THEN spec[where x="i"], THEN spec[where x="ans"]]
    note R2 = S2[THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)]]
    show ?thesis using R1 R2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxSumIncreasingSequence_entail_wit_6 [max_sum_increasing_sequence_goal_vc_proofs]: "vc.maxSumIncreasingSequence_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    note P0 = proof_of_maxSumIncreasingSequence_entail_wit_6_split_goal_1
    note S0 = proof_of_maxSumIncreasingSequence_entail_wit_6_split_goal_spatial
    note P = P0[THEN spec, of l, THEN spec, of n, THEN spec, of d, THEN spec, of i, THEN spec, of ans]
    note S = S0[THEN spec, of l, THEN spec, of n, THEN spec, of d, THEN spec, of i, THEN spec, of ans]
    show ?thesis using P S H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by blast
  qed
  done

end

end
