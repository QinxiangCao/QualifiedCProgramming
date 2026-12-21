theory maximum_subarray_proof_manual
  imports maximum_subarray_goal maximum_subarray_proof_auto

  maximum_subarray_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: maximum_subarray_goal.maximum_subarray_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_max_return_wit_1_split_goal_1: "vc.max_return_wit_1_split_goal_1"
  unfolding  max_Z_def by auto

lemma proof_of_max_return_wit_2_split_goal_1: "vc.max_return_wit_2_split_goal_1"
  unfolding  max_Z_def by auto

lemma proof_of_max_sub_array_safety_wit_6_split_goal_1: "vc.max_sub_array_safety_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for l arr n i cur res
proof -
  have idx: "0 \<le> i \<and> nat i < length l" using h(1,4,5)
    by (simp add: Zlength_def; linarith)
  have elem: "Znth i l 0 \<le> 10000"
    using h(14) idx by (auto simp: List.list_all_iff Znth_def)
  have bound: "cur + Znth i l 0 \<le> 2147483647" using h(8) elem by linarith
  show ?thesis
    using bound by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
qed
  done

lemma proof_of_max_sub_array_safety_wit_6_split_goal_2: "vc.max_sub_array_safety_wit_6_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for l arr n i cur res
proof -
  have idx: "0 \<le> i \<and> nat i < length l" using h(1,4,5)
    by (simp add: Zlength_def; linarith)
  have elem: "-10000 \<le> Znth i l 0"
    using h(13) idx by (auto simp: List.list_all_iff Znth_def)
  have bound: "-2147483648 \<le> cur + Znth i l 0" using h(7) elem by linarith
  show ?thesis
    using bound by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
qed
  done

lemma proof_of_max_sub_array_entail_wit_1_split_goal_1: "vc.max_sub_array_entail_wit_1_split_goal_1"
  by (intro allI impI; rule MaxSubarraySumPrefix_single; linarith)

lemma proof_of_max_sub_array_entail_wit_1_split_goal_2: "vc.max_sub_array_entail_wit_1_split_goal_2"
  by (intro allI impI; rule MaxSuffixSumPrefix_single; linarith)

lemma proof_of_max_sub_array_entail_wit_1_split_goal_3: "vc.max_sub_array_entail_wit_1_split_goal_3"
  apply (intro allI impI)
  subgoal for l n
    by (cases l; auto simp: Znth_def; linarith)
  done

lemma proof_of_max_sub_array_entail_wit_1_split_goal_4: "vc.max_sub_array_entail_wit_1_split_goal_4"
  apply (intro allI impI)
  subgoal for l n by (cases l; auto simp: Znth_def)
  done

lemma proof_of_max_sub_array_entail_wit_1_split_goal_5: "vc.max_sub_array_entail_wit_1_split_goal_5"
  using proof_of_max_sub_array_entail_wit_1_split_goal_3
  by assumption

lemma proof_of_max_sub_array_entail_wit_1_split_goal_6: "vc.max_sub_array_entail_wit_1_split_goal_6"
  using proof_of_max_sub_array_entail_wit_1_split_goal_4
  by assumption

lemma proof_of_max_sub_array_entail_wit_2_split_goal_1: "vc.max_sub_array_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n i cur res retval retval_2
  proof -
    have b: "0 \<le> i" "i + 1 \<le> Zlength l" using H by linarith+
    have s: "MaxSuffixSumPrefix l (i + 1) retval"
      using MaxSuffixSumPrefix_step[OF b H(13)] H(2) by simp
    show ?thesis using MaxSubarraySumPrefix_step[OF H(14) s] H(1) by simp
  qed
  done

lemma proof_of_max_sub_array_entail_wit_2_split_goal_2: "vc.max_sub_array_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n i cur res retval retval_2
  proof -
    have b: "0 \<le> i" "i + 1 \<le> Zlength l" using H by linarith+
    show ?thesis using MaxSuffixSumPrefix_step[OF b H(13)] H(2) by simp
  qed
  done

lemma proof_of_max_sub_array_entail_wit_2_split_goal_3: "vc.max_sub_array_entail_wit_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for l n i cur res retval retval_2
  proof -
    have bound: "retval \<le> 1000000000"
      using suffix_upper__maximum_subarray[OF H(7,3,6,5,13,16)] H(2) by simp
    show ?thesis using bound H(1,12) by (simp add: max_Z_def)
  qed
  done

lemma proof_of_max_sub_array_entail_wit_2_split_goal_4: "vc.max_sub_array_entail_wit_2_split_goal_4"
  by (intro allI impI; simp_all add: max_Z_def)

lemma proof_of_max_sub_array_entail_wit_2_split_goal_5: "vc.max_sub_array_entail_wit_2_split_goal_5"
  apply (intro allI impI)
  subgoal premises H for l n i cur res retval retval_2
    using suffix_upper__maximum_subarray[OF H(7,3,6,5,13,16)] H(2) by simp
  done

lemma proof_of_max_sub_array_entail_wit_2_split_goal_6: "vc.max_sub_array_entail_wit_2_split_goal_6"
  apply (intro allI impI)
  subgoal premises H for l n i cur res retval retval_2
  proof -
    have lower: "lowerbound (-10000) l"
      using H(15) by (simp add: lowerbound_set_iff list_all_iff)
    have b: "0 \<le> i" "i < Zlength l" using H by linarith+
    have at: "-10000 \<le> Znth i l 0" by (rule lowerbound_Znth[OF lower b])
    show ?thesis using H(2) at by (simp add: max_Z_def)
  qed
  done

lemma proof_of_max_sub_array_return_wit_1_split_goal_1: "vc.max_sub_array_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal for l n i cur res
    by (subgoal_tac "i = n"; simp; linarith)
  done

lemma proof_of_max_return_wit_1 [maximum_subarray_goal_vc_proofs]: "vc.max_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b
  proof -
    have eq: "a = max_Z a b"
      using proof_of_max_return_wit_1_split_goal_1[rule_format, OF H] .
    show ?thesis using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_max_return_wit_2 [maximum_subarray_goal_vc_proofs]: "vc.max_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b
  proof -
    have eq: "b = max_Z a b"
      using proof_of_max_return_wit_2_split_goal_1[rule_format, OF H] .
    show ?thesis using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_max_sub_array_safety_wit_6 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for l arr n i cur res
  proof -
    note upper = proof_of_max_sub_array_safety_wit_6_split_goal_1
      [rule_format, OF h]
    note lower = proof_of_max_sub_array_safety_wit_6_split_goal_2
      [rule_format, OF h]
    show ?thesis using upper lower
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def)
  qed
  done

lemma proof_of_max_sub_array_entail_wit_1 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for l n
  proof -
    have a: "MaxSubarraySumPrefix l 1 (Znth 0 l 0)"
      using proof_of_max_sub_array_entail_wit_1_split_goal_1
      by (elim allE[of _ l] allE[of _ n]; use h in simp)
    have b: "MaxSuffixSumPrefix l 1 (Znth 0 l 0)"
      using proof_of_max_sub_array_entail_wit_1_split_goal_2
      by (elim allE[of _ l] allE[of _ n]; use h in simp)
    have c: "Znth 0 l 0 \<le> 1000000000"
      using proof_of_max_sub_array_entail_wit_1_split_goal_3
      by (elim allE[of _ l] allE[of _ n]; use h in simp)
    have d: "-10000 \<le> Znth 0 l 0"
      using proof_of_max_sub_array_entail_wit_1_split_goal_4
      by (elim allE[of _ l] allE[of _ n]; use h in simp)
    have e: "Znth 0 l 0 \<le> 1000000000"
      using proof_of_max_sub_array_entail_wit_1_split_goal_5
      by (elim allE[of _ l] allE[of _ n]; use h in simp)
    have f: "-10000 \<le> Znth 0 l 0"
      using proof_of_max_sub_array_entail_wit_1_split_goal_6
      by (elim allE[of _ l] allE[of _ n]; use h in simp)
    show ?thesis
      using a b c d e f
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_max_sub_array_entail_wit_2 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i cur res retval retval_2
  proof -
    have s1: "MaxSubarraySumPrefix l (i + 1) retval_2"
      using proof_of_max_sub_array_entail_wit_2_split_goal_1[rule_format, OF H] .
    have s2: "MaxSuffixSumPrefix l (i + 1) retval"
      using proof_of_max_sub_array_entail_wit_2_split_goal_2[rule_format, OF H] .
    have s3: "retval_2 \<le> 1000000000"
      using proof_of_max_sub_array_entail_wit_2_split_goal_3[rule_format, OF H] .
    have s4: "-10000 \<le> retval_2"
      using proof_of_max_sub_array_entail_wit_2_split_goal_4[rule_format, OF H] .
    have s5: "retval \<le> 1000000000"
      using proof_of_max_sub_array_entail_wit_2_split_goal_5[rule_format, OF H] .
    have s6: "-10000 \<le> retval"
      using proof_of_max_sub_array_entail_wit_2_split_goal_6[rule_format, OF H] .
    show ?thesis using s1 s2 s3 s4 s5 s6
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_max_sub_array_return_wit_1 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for l n i cur res
  proof -
    have a: "MaxSubarraySumPrefix l n res"
      using proof_of_max_sub_array_return_wit_1_split_goal_1
      by (elim allE[of _ l] allE[of _ n] allE[of _ res] allE[of _ cur] allE[of _ i]; use h in simp)
    show ?thesis using a
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

end

end

