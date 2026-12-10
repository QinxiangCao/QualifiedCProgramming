theory longest_increasing_subsequence_proof_manual
  imports longest_increasing_subsequence_goal longest_increasing_subsequence_proof_auto

  longest_increasing_subsequence_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: longest_increasing_subsequence_goal.longest_increasing_subsequence_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_lengthOfLIS_entail_wit_1_split_goal_1: "vc.lengthOfLIS_entail_wit_1_split_goal_1"
  unfolding LISBestSoFar_def by simp

lemma proof_of_lengthOfLIS_entail_wit_1_split_goal_2: "vc.lengthOfLIS_entail_wit_1_split_goal_2"
  unfolding LISDPTablePrefix_def by auto

lemma proof_of_lengthOfLIS_entail_wit_1_split_goal_3: "vc.lengthOfLIS_entail_wit_1_split_goal_3"
  by auto

lemma proof_of_lengthOfLIS_entail_wit_1_split_goal_4: "vc.lengthOfLIS_entail_wit_1_split_goal_4"
  by simp

lemma proof_of_lengthOfLIS_entail_wit_2_split_goal_1: "vc.lengthOfLIS_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n dp i ans
  proof -
    have I: "0 \<le> i \<and> i < Zlength l" using H by simp
    have T: "LISDPTablePrefixFacts l dp i"
      by (rule lis_table_facts; use H I in auto)
    show ?thesis by (rule lis_inner_pure[OF lis_inner_progress_init__inner_foundations[OF T I]])
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_2_split_goal_2: "vc.lengthOfLIS_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n dp i ans k
  proof (cases "k < i")
    case True
    have K: "0 \<le> k \<and> k < Zlength dp" using H True by auto
    have N: "Znth k (dp@[1]) 0 = Znth k dp 0"
      by (rule znth_app_singleton_old__inner_transitions[OF K])
    show ?thesis using H True by (simp add: N)
  next
    case False
    have K: "k = i" using H False by linarith
    have L: "Zlength dp = i" using H by simp
    have N: "Znth i (dp@[1]) 0 = 1"
      using znth_app_singleton_last__inner_transitions[where xs=dp and x=1]
      by (simp only: L)
    show ?thesis using H by (simp add: K N)
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_2_split_goal_3: "vc.lengthOfLIS_entail_wit_2_split_goal_3"
  by simp

lemma proof_of_lengthOfLIS_entail_wit_3_2_split_goal_1: "vc.lengthOfLIS_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n dp i j ans
  proof -
    have F: "LISInnerProgressFacts l dp i j"
      by (rule lis_inner_facts; use H in auto)
    have N: "LISInnerProgressFacts l dp i (j+1)"
      by (rule lis_inner_progress_skip_dominated__inner_transitions[OF F]; use H in auto)
    show ?thesis by (rule lis_inner_pure[OF N])
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_3_3_split_goal_1: "vc.lengthOfLIS_entail_wit_3_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n dp i j ans
  proof -
    have F: "LISInnerProgressFacts l dp i j"
      by (rule lis_inner_facts; use H in auto)
    have N: "LISInnerProgressFacts l dp i (j+1)"
      by (rule lis_inner_progress_skip_nonincreasing__inner_transitions[OF F]; use H in auto)
    show ?thesis by (rule lis_inner_pure[OF N])
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_4_split_goal_1: "vc.lengthOfLIS_entail_wit_4_split_goal_1"
  proof (intro allI impI)
  fix l n d i j ans
  assume H: "i \<le> j" "1 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> i" "i < n" "0 \<le> j" "j \<le> i" "1 \<le> ans" "ans \<le> n"
    "LISBestSoFar l i ans" "Zlength d = i+1"
    "\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow> 1 \<le> Znth k d 0 \<and> Znth k d 0 \<le> k+1"
    "LISInnerProgress l d i j"
  have J: "j = i" using H(1,8) by linarith
  have F: "LISInnerProgressFacts l d i i"
    using lis_inner_facts[of i l i d] H J by auto
  show "LISDPTablePrefix l d (i+1)"
    by (rule lis_table_pure[OF lis_inner_progress_complete__inner_transitions[OF F]])
qed

lemma proof_of_lengthOfLIS_entail_wit_4_split_goal_2: "(\<forall> (l::(int list)) (numsSize_pre::int) (d_2::(int list)) (ans::int) (j::int) (i::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize_pre) \<longrightarrow>
      (numsSize_pre <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize_pre) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize_pre) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d_2) = (i + 1)) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_2 d_2 0)) & ((Znth k_2 d_2 0) <= (k_2 + 1))))) \<longrightarrow>
      (LISInnerProgress l d_2 i j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d_2 0)) & ((Znth k d_2 0) <= (k + 1)))))))"
  by auto

lemma proof_of_lengthOfLIS_entail_wit_5_1_split_goal_1: "vc.lengthOfLIS_entail_wit_5_1_split_goal_1"
  proof (intro allI impI)
  fix l n d i ans
  assume H: "ans < Znth (i-0) d 0" "1 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> i" "i < n" "1 \<le> ans" "ans \<le> n" "LISBestSoFar l i ans"
    "Zlength d = i+1"
    "\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow> 1 \<le> Znth k d 0 \<and> Znth k d 0 \<le> k+1"
    "LISDPTablePrefix l d (i+1)"
  have B: "1 \<le> Znth i d 0 \<and> Znth i d 0 \<le> i+1" using H(11)[THEN spec, of i] H(5) by auto
  have I: "0 < i" using H(1,5,7) B by (cases "i=0") auto
  have O: "LISPrefix l i ans" using H(9) I unfolding LISBestSoFar_def by auto
  have C: "LISEndingAtLength l i (Znth i d 0)"
    using H(12) H(5) unfolding LISDPTablePrefix_def by auto
  have F: "LISBestSoFarFacts l (i+1) (max ans (Znth i d 0))"
    by (rule lis_best_so_far_step__outer_best_update[OF _ O C]; use H(4-6) in auto)
  show "LISBestSoFar l (i+1) (Znth (i-0) d 0)"
    using F H(1) unfolding LISBestSoFarFacts_def LISBestSoFar_def by auto
qed

lemma proof_of_lengthOfLIS_entail_wit_5_1_split_goal_2: "(\<forall> (l::(int list)) (numsSize_pre::int) (d_2::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d_2 0) > ans) \<longrightarrow>
      (1 <= numsSize_pre) \<longrightarrow>
      (numsSize_pre <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize_pre) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize_pre) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d_2) = (i + 1)) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_2 d_2 0)) & ((Znth k_2 d_2 0) <= (k_2 + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d_2 (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d_2 0)) & ((Znth k d_2 0) <= (k + 1)))))))"
  by auto

lemma proof_of_lengthOfLIS_entail_wit_5_2_split_goal_1: "vc.lengthOfLIS_entail_wit_5_2_split_goal_1"
  proof (intro allI impI)
  fix l n d i ans
  assume H: "Znth (i-0) d 0 \<le> ans" "1 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> i" "i < n" "1 \<le> ans" "ans \<le> n" "LISBestSoFar l i ans"
    "Zlength d = i+1"
    "\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow> 1 \<le> Znth k d 0 \<and> Znth k d 0 \<le> k+1"
    "LISDPTablePrefix l d (i+1)"
  have I: "0 \<le> i \<and> i < Zlength l" using H(4-6) by auto
  have C: "LISEndingAtLength l i (Znth i d 0)"
    using H(12) H(5) unfolding LISDPTablePrefix_def by auto
  show "LISBestSoFar l (i+1) ans"
  proof (cases "i=0")
    case True
    have A: "ans=1" using H(9) True unfolding LISBestSoFar_def by auto
    have D: "Znth i d 0 = 1" using H(11)[THEN spec, of i] True by auto
    have P: "LISPrefix l (i+1) (max 0 (Znth i d 0))"
      using lis_prefix_step_max__outer_best_update[OF I _ C] lis_prefix_empty__outer_best_update[of l] True by simp
    show ?thesis using P True A D unfolding LISBestSoFar_def by auto
  next
    case False
    have O: "LISPrefix l i ans" using H(9) H(5) False unfolding LISBestSoFar_def by auto
    have F: "LISBestSoFarFacts l (i+1) (max ans (Znth i d 0))"
      by (rule lis_best_so_far_step__outer_best_update[OF I O C])
    show ?thesis using F H(1) unfolding LISBestSoFarFacts_def LISBestSoFar_def by auto
  qed
qed

lemma proof_of_lengthOfLIS_entail_wit_5_2_split_goal_2: "(\<forall> (l::(int list)) (numsSize_pre::int) (d_2::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d_2 0) <= ans) \<longrightarrow>
      (1 <= numsSize_pre) \<longrightarrow>
      (numsSize_pre <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize_pre) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize_pre) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize_pre) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d_2) = (i + 1)) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_2 d_2 0)) & ((Znth k_2 d_2 0) <= (k_2 + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d_2 (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d_2 0)) & ((Znth k d_2 0) <= (k + 1)))))))"
  by auto

lemma proof_of_lengthOfLIS_entail_wit_6_split_goal_1: "vc.lengthOfLIS_entail_wit_6_split_goal_1"
  proof (intro allI impI)
  fix l n d i ans
  assume H: "n \<le> i" "1 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> i" "i \<le> n" "1 \<le> ans" "ans \<le> n" "Zlength d = i"
    "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> 1 \<le> Znth k d 0 \<and> Znth k d 0 \<le> k+1"
    "LISDPTablePrefix l d i" "LISBestSoFar l i ans"
  have E: "i=n" using H(1,6) by linarith
  have P: "LISLength l ans" using H(2,4,12) E unfolding LISBestSoFar_def LISLength_def by auto
  show "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon FunAssertion.SL.join
      (IntArray.seg (CNotation.eval_addr_expr (RE_addr_of (LE_var ''dp''))) 0 i d) (IntArray.undef_seg (CNotation.eval_addr_expr (RE_addr_of (LE_var ''dp''))) i 100000))
      (DerivedNamesSig.coq_prop (LISLength l ans))"
    using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by auto
qed

lemma proof_of_lengthOfLIS_entail_wit_6_split_goal_spatial: "vc.lengthOfLIS_entail_wit_6_split_goal_spatial"
  proof (intro allI impI)
  fix l n d i ans
  assume H: "n \<le> i" "1 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> i" "i \<le> n" "1 \<le> ans" "ans \<le> n" "Zlength d = i"
    "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> 1 \<le> Znth k d 0 \<and> Znth k d 0 \<le> k+1"
    "LISDPTablePrefix l d i" "LISBestSoFar l i ans"
  let ?x = "CNotation.eval_addr_expr (RE_addr_of (LE_var ''dp''))"
  have W: "IntArray.seg ?x 0 i d \<subseteq> IntArray.undef_seg ?x 0 i"
    using IntArray.seg_to_undef_seg[of ?x 0 i d]
    unfolding DerivedNamesSig.derivable1_def by auto
  have M: "DerivedNamesSig.sepcon FunAssertion.SL.join
      (IntArray.undef_seg ?x 0 i) (IntArray.undef_seg ?x i 100000)
      \<subseteq> IntArray.undef_full ?x 100000"
    using IntArray.undef_seg_merge_to_undef_full[of 0 i 100000 ?x] H(3,5,6)
    unfolding DerivedNamesSig.derivable1_def by auto
  show "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon FunAssertion.SL.join
      (IntArray.seg ?x 0 i d) (IntArray.undef_seg ?x i 100000))
      (IntArray.undef_full ?x 100000)" using W M
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
qed

lemma proof_of_lengthOfLIS_entail_wit_1 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    note SA = proof_of_lengthOfLIS_entail_wit_1_split_goal_1[THEN spec[where x=l], THEN spec[where x=n]]
    have A: "LISBestSoFar l 0 1"
      by (rule mp[OF mp[OF mp[OF mp[OF mp[OF SA H(1)] H(2)] H(3)] H(4)] H(5)])
    note SB = proof_of_lengthOfLIS_entail_wit_1_split_goal_2[THEN spec[where x=l], THEN spec[where x=n]]
    have B: "LISDPTablePrefix l [] 0"
      by (rule mp[OF mp[OF mp[OF mp[OF mp[OF SB H(1)] H(2)] H(3)] H(4)] H(5)])
    note SC = proof_of_lengthOfLIS_entail_wit_1_split_goal_3[THEN spec[where x=l], THEN spec[where x=n]]
    have C: "\<forall>k::int. 0 \<le> k \<and> k < 0 \<longrightarrow> 1 \<le> Znth k ([]::int list) 0 \<and> Znth k ([]::int list) 0 \<le> k+1"
      by (rule mp[OF mp[OF mp[OF mp[OF mp[OF SC H(1)] H(2)] H(3)] H(4)] H(5)])
    note SD = proof_of_lengthOfLIS_entail_wit_1_split_goal_4[THEN spec[where x=l], THEN spec[where x=n]]
    have D: "Zlength ([]::int list) = 0"
      by (rule mp[OF mp[OF mp[OF mp[OF mp[OF SD H(1)] H(2)] H(3)] H(4)] H(5)])
    show ?thesis using A B C D
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_2 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n dp i ans
  proof -
    note SA = proof_of_lengthOfLIS_entail_wit_2_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=dp], THEN spec[where x=i], THEN spec[where x=ans]]
    have A: "LISInnerProgress l (dp@[1]) i 0"
      by (rule mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF SA H(1)] H(2)] H(3)] H(4)] H(5)] H(6)] H(7)] H(8)] H(9)] H(10)] H(11)] H(12)])
    note SB = proof_of_lengthOfLIS_entail_wit_2_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=dp], THEN spec[where x=i], THEN spec[where x=ans]]
    have B: "\<forall>k::int. 0 \<le> k \<and> k < i+1 \<longrightarrow> 1 \<le> Znth k (dp@[1]) 0 \<and> Znth k (dp@[1]) 0 \<le> k+1"
      by (rule mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF SB H(1)] H(2)] H(3)] H(4)] H(5)] H(6)] H(7)] H(8)] H(9)] H(10)] H(11)] H(12)])
    note SC = proof_of_lengthOfLIS_entail_wit_2_split_goal_3[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=dp], THEN spec[where x=i], THEN spec[where x=ans]]
    have C: "Zlength (dp@[1]) = i+1"
      by (rule mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF mp[OF SC H(1)] H(2)] H(3)] H(4)] H(5)] H(6)] H(7)] H(8)] H(9)] H(10)] H(11)] H(12)])
    show ?thesis using A B C
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_3_1 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_3_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l nums n dp i j ans
  proof -
    let ?d = "replace_Znth i (Znth j dp 0 + 1) dp"
    have F: "LISInnerProgressFacts l dp i j"
      by (rule lis_inner_facts; use H in auto)
    have N: "LISInnerProgressFacts l ?d i (j+1)"
      by (rule lis_inner_progress_take_candidate__inner_transitions[OF F]; use H in auto)
    have P: "LISInnerProgress l ?d i (j+1)" by (rule lis_inner_pure[OF N])
    have B: "\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow> 1 \<le> Znth k ?d 0 \<and> Znth k ?d 0 \<le> k+1"
      by (rule lis_inner_bounds[OF N])
    have L: "Zlength ?d = i+1" using N unfolding LISInnerProgressFacts_def by blast
    have J: "0 \<le> j+1 \<and> j+1 \<le> i" using H(3,9) by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises S for m
        unfolding DerivedNamesSig.exp_def
        apply (simp only: mem_Collect_eq)
        apply (rule exI[where x="?d"])
        using S H P B L J
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def store_array_def
          sep_swap__lis[OF FunAssertion.SL.join_comm])
      done
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_3_2 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n dp i j ans
  proof -
    note T = spec[OF proof_of_lengthOfLIS_entail_wit_3_2_split_goal_1, where x=l]
    note T = spec[OF T, where x=n]
    note T = spec[OF T, where x=dp]
    note T = spec[OF T, where x=i]
    note T = spec[OF T, where x=j]
    note T = spec[OF T, where x=ans]
    note T = mp[OF T H(1)]
    note T = mp[OF T H(2)]
    note T = mp[OF T H(3)]
    note T = mp[OF T H(4)]
    note T = mp[OF T H(5)]
    note T = mp[OF T H(6)]
    note T = mp[OF T H(7)]
    note T = mp[OF T H(8)]
    note T = mp[OF T H(9)]
    note T = mp[OF T H(10)]
    note T = mp[OF T H(11)]
    note T = mp[OF T H(12)]
    note T = mp[OF T H(13)]
    note T = mp[OF T H(14)]
    note T = mp[OF T H(15)]
    note T = mp[OF T H(16)]
    have P: "LISInnerProgress l dp i (j+1)" by (rule T)
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_3_3 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_3_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n dp i j ans
  proof -
    note T = spec[OF proof_of_lengthOfLIS_entail_wit_3_3_split_goal_1, where x=l]
    note T = spec[OF T, where x=n]
    note T = spec[OF T, where x=dp]
    note T = spec[OF T, where x=i]
    note T = spec[OF T, where x=j]
    note T = spec[OF T, where x=ans]
    note T = mp[OF T H(1)]
    note T = mp[OF T H(2)]
    note T = mp[OF T H(3)]
    note T = mp[OF T H(4)]
    note T = mp[OF T H(5)]
    note T = mp[OF T H(6)]
    note T = mp[OF T H(7)]
    note T = mp[OF T H(8)]
    note T = mp[OF T H(9)]
    note T = mp[OF T H(10)]
    note T = mp[OF T H(11)]
    note T = mp[OF T H(12)]
    note T = mp[OF T H(13)]
    note T = mp[OF T H(14)]
    note T = mp[OF T H(15)]
    have P: "LISInnerProgress l dp i (j+1)" by (rule T)
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_4 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i j ans
  proof -
    note A0 = proof_of_lengthOfLIS_entail_wit_4_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=ans]]
    note A1 = mp[OF A0 H(1)]
    note A2 = mp[OF A1 H(2)]
    note A3 = mp[OF A2 H(3)]
    note A4 = mp[OF A3 H(4)]
    note A5 = mp[OF A4 H(5)]
    note A6 = mp[OF A5 H(6)]
    note A7 = mp[OF A6 H(7)]
    note A8 = mp[OF A7 H(8)]
    note A9 = mp[OF A8 H(9)]
    note A10 = mp[OF A9 H(10)]
    note A11 = mp[OF A10 H(11)]
    note A12 = mp[OF A11 H(12)]
    note A13 = mp[OF A12 H(13)]
    note A14 = mp[OF A13 H(14)]
    note B0 = proof_of_lengthOfLIS_entail_wit_4_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=ans], THEN spec[where x=j], THEN spec[where x=i]]
    note B1 = mp[OF B0 H(1)]
    note B2 = mp[OF B1 H(2)]
    note B3 = mp[OF B2 H(3)]
    note B4 = mp[OF B3 H(4)]
    note B5 = mp[OF B4 H(5)]
    note B6 = mp[OF B5 H(6)]
    note B7 = mp[OF B6 H(7)]
    note B8 = mp[OF B7 H(8)]
    note B9 = mp[OF B8 H(9)]
    note B10 = mp[OF B9 H(10)]
    note B11 = mp[OF B10 H(11)]
    note B12 = mp[OF B11 H(12)]
    note B13 = mp[OF B12 H(13)]
    note B14 = mp[OF B13 H(14)]
    show ?thesis using A14 B14
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_5_1 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    note A0 = proof_of_lengthOfLIS_entail_wit_5_1_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=ans]]
    note A1 = mp[OF A0 H(1)]
    note A2 = mp[OF A1 H(2)]
    note A3 = mp[OF A2 H(3)]
    note A4 = mp[OF A3 H(4)]
    note A5 = mp[OF A4 H(5)]
    note A6 = mp[OF A5 H(6)]
    note A7 = mp[OF A6 H(7)]
    note A8 = mp[OF A7 H(8)]
    note A9 = mp[OF A8 H(9)]
    note A10 = mp[OF A9 H(10)]
    note A11 = mp[OF A10 H(11)]
    note A12 = mp[OF A11 H(12)]
    note B0 = proof_of_lengthOfLIS_entail_wit_5_1_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=ans]]
    note B1 = mp[OF B0 H(1)]
    note B2 = mp[OF B1 H(2)]
    note B3 = mp[OF B2 H(3)]
    note B4 = mp[OF B3 H(4)]
    note B5 = mp[OF B4 H(5)]
    note B6 = mp[OF B5 H(6)]
    note B7 = mp[OF B6 H(7)]
    note B8 = mp[OF B7 H(8)]
    note B9 = mp[OF B8 H(9)]
    note B10 = mp[OF B9 H(10)]
    note B11 = mp[OF B10 H(11)]
    note B12 = mp[OF B11 H(12)]
    show ?thesis using A12 B12
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_5_2 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_5_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    note A0 = proof_of_lengthOfLIS_entail_wit_5_2_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=ans]]
    note A1 = mp[OF A0 H(1)]
    note A2 = mp[OF A1 H(2)]
    note A3 = mp[OF A2 H(3)]
    note A4 = mp[OF A3 H(4)]
    note A5 = mp[OF A4 H(5)]
    note A6 = mp[OF A5 H(6)]
    note A7 = mp[OF A6 H(7)]
    note A8 = mp[OF A7 H(8)]
    note A9 = mp[OF A8 H(9)]
    note A10 = mp[OF A9 H(10)]
    note A11 = mp[OF A10 H(11)]
    note A12 = mp[OF A11 H(12)]
    note B0 = proof_of_lengthOfLIS_entail_wit_5_2_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=ans]]
    note B1 = mp[OF B0 H(1)]
    note B2 = mp[OF B1 H(2)]
    note B3 = mp[OF B2 H(3)]
    note B4 = mp[OF B3 H(4)]
    note B5 = mp[OF B4 H(5)]
    note B6 = mp[OF B5 H(6)]
    note B7 = mp[OF B6 H(7)]
    note B8 = mp[OF B7 H(8)]
    note B9 = mp[OF B8 H(9)]
    note B10 = mp[OF B9 H(10)]
    note B11 = mp[OF B10 H(11)]
    note B12 = mp[OF B11 H(12)]
    show ?thesis using A12 B12
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_lengthOfLIS_entail_wit_6 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n d i ans
  proof -
    note A0 = proof_of_lengthOfLIS_entail_wit_6_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=ans]]
    note A1 = mp[OF A0 H(1)]
    note A2 = mp[OF A1 H(2)]
    note A3 = mp[OF A2 H(3)]
    note A4 = mp[OF A3 H(4)]
    note A5 = mp[OF A4 H(5)]
    note A6 = mp[OF A5 H(6)]
    note A7 = mp[OF A6 H(7)]
    note A8 = mp[OF A7 H(8)]
    note A9 = mp[OF A8 H(9)]
    note A10 = mp[OF A9 H(10)]
    note A11 = mp[OF A10 H(11)]
    note A12 = mp[OF A11 H(12)]
    note B0 = proof_of_lengthOfLIS_entail_wit_6_split_goal_spatial[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=d], THEN spec[where x=i], THEN spec[where x=ans]]
    note B1 = mp[OF B0 H(1)]
    note B2 = mp[OF B1 H(2)]
    note B3 = mp[OF B2 H(3)]
    note B4 = mp[OF B3 H(4)]
    note B5 = mp[OF B4 H(5)]
    note B6 = mp[OF B5 H(6)]
    note B7 = mp[OF B6 H(7)]
    note B8 = mp[OF B7 H(8)]
    note B9 = mp[OF B8 H(9)]
    note B10 = mp[OF B9 H(10)]
    note B11 = mp[OF B10 H(11)]
    note B12 = mp[OF B11 H(12)]
    show ?thesis using A12 B12
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

end

end
