theory majority_element_proof_manual
  imports majority_element_goal majority_element_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: majority_element_goal.majority_element_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store



lemma proof_of_majorityElement_entail_wit_1 [majority_element_goal_vc_proofs]: "vc.majorityElement_entail_wit_1"
  apply (rule disjI1)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
  apply (simp only: mem_Collect_eq)
  apply (intro allI impI)
  subgoal premises h for l nums_pre numsSize_pre x_2 m
  proof -
    have h_nonneg: "0 \<le> numsSize_pre" using h(2) by linarith
    have h_init: "MajorityOnReduced x_2 0 0 l"
      by (rule majority_on_reduced_init[OF h(1)])
    show ?thesis
      apply (rule exI[where x=x_2])
      apply (rule exI[where x="[]"])
      apply (rule exI[where x=l])
      using h h_nonneg h_init by (simp add: Zlength_def)
  qed
  done

lemma proof_of_majorityElement_entail_wit_2_1 [majority_element_goal_vc_proofs]: "vc.majorityElement_entail_wit_2_1"
  apply (rule disjI1)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for l p n x l1 l2 i v c m
  proof -
    have len: "Zlength l = n"
      using IntArray.full_Zlength[of p n l] H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by (auto split: if_splits)
    have shape: "\<exists>a t. l2 = a # t \<and> Znth i l 0 = a"
      using app_Znth_suffix_cons[of i l1 l2 0] H len by auto
    obtain a t where S: "l2 = a # t" "Znth i l 0 = a" using shape by blast
    have R: "MajorityOnReduced x a 1 t"
      using H S majority_on_reduced_reset[of x c a t]
      unfolding MajorityOnReduced_def by auto
    show ?thesis
      unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=x])
      apply (rule exI[where x="l1 @ [a]"])
      apply (rule exI[where x=t])
      using H S R by (auto simp: Zlength_def)
  qed
  done

lemma proof_of_majorityElement_entail_wit_2_2 [majority_element_goal_vc_proofs]: "vc.majorityElement_entail_wit_2_2"
  apply (rule disjI1)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for l p n x l1 l2 i v c m
  proof -
    have len: "Zlength l = n"
      using IntArray.full_Zlength[of p n l] H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by (auto split: if_splits)
    have idx: "i < Zlength (l1 @ l2)" using H(3,4) len by simp
    obtain a rest where tail: "l2 = a # rest" and at: "Znth i (l1 @ l2) 0 = a"
      using app_Znth_suffix_cons[OF H(5) idx, of 0] by blast
    have ac: "a = c" using H(1,4) at by simp
    have reduced: "MajorityOnReduced x c (v + 1) rest"
      using majority_on_reduced_same[OF H(10)] H(13) tail ac
      unfolding MajorityOnReduced_def by simp
    show ?thesis
      unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=x])
      apply (rule exI[where x="l1 @ [a]"])
      apply (rule exI[where x=rest])
      using H tail reduced by (auto simp: Zlength_def; linarith)
  qed
  done

lemma proof_of_majorityElement_entail_wit_2_3 [majority_element_goal_vc_proofs]: "vc.majorityElement_entail_wit_2_3"
  apply (rule disjI1)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for l p n x l1 l2 i v c m
  proof -
    have len: "Zlength l = n"
      using IntArray.full_Zlength[of p n l] H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by (auto split: if_splits)
    have idx: "i < Zlength (l1 @ l2)" using H(3,4) len by simp
    obtain a rest where tail: "l2 = a # rest" and at: "Znth i (l1 @ l2) 0 = a"
      using app_Znth_suffix_cons[OF H(5) idx, of 0] by blast
    have ac: "a \<noteq> c" using H(1,4) at by simp
    have vp: "0 < v" using H(2,10) by linarith
    have reduced: "MajorityOnReduced x c (v + (-1)) rest"
      using majority_on_reduced_cancel[OF vp ac] H(13) tail
      unfolding MajorityOnReduced_def by simp
    show ?thesis
      unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=x])
      apply (rule exI[where x="l1 @ [a]"])
      apply (rule exI[where x=rest])
      using H tail reduced by (auto simp: Zlength_def; linarith)
  qed
  done

lemma proof_of_majorityElement_return_wit_1 [majority_element_goal_vc_proofs]: "vc.majorityElement_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l nums_pre numsSize_pre x l1 l2 i vote candidate m
  proof -
    note len_rule = IntArray.full_Zlength[of nums_pre numsSize_pre l]
    have len: "Zlength l = numsSize_pre"
      using len_rule H(12)
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by blast
    have end_index: "i = numsSize_pre" using H(1,5) by linarith
    have suffix_empty: "l2 = []"
      using len H(2,3) end_index by (simp add: Zlength_def)
    have reduced: "IsMajorityElement x (repeated candidate vote)"
      using H(11) suffix_empty by (simp add: MajorityOnReduced_def)
    have same: "x = candidate"
      by (rule majority_of_repeated_eq[OF H(8) reduced])
    have result: "IsMajorityElement candidate l" using H(10) same by simp
    show ?thesis using result H(12) by simp
  qed
  done

end

end

