theory strcmp_proof_manual
  imports strcmp_goal strcmp_proof_auto "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strcmp_goal.strcmp_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_strcmp_safety_wit_5_split_goal_1: "vc.strcmp_safety_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0 \<le> (2147483647::int)"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strcmp_safety_wit_5_split_goal_2: "vc.strcmp_safety_wit_5_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "(-2147483648::int) \<le> Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strcmp_safety_wit_6_split_goal_1: "vc.strcmp_safety_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0 \<le> (2147483647::int)"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strcmp_safety_wit_6_split_goal_2: "vc.strcmp_safety_wit_6_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "(-2147483648::int) \<le> Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strcmp_entail_wit_1_split_goal_1: "vc.strcmp_entail_wit_1_split_goal_1"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strcmp_entail_wit_1_split_goal_2: "vc.strcmp_entail_wit_1_split_goal_2"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strcmp_entail_wit_1_split_goal_3: "vc.strcmp_entail_wit_1_split_goal_3"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strcmp_entail_wit_2_split_goal_1: "vc.strcmp_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 i
  proof -
    have nonzero: "Znth i (Stdlib_StringLib.c_string str2) 0 \<noteq> 0"
      using h(1) h(2) by metis
    have "i < Stdlib_StringLib.string_length str2"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt; fact h nonzero)
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strcmp_entail_wit_2_split_goal_2: "vc.strcmp_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for str1 str2 i
  proof -
    have nonzero: "Znth i (Stdlib_StringLib.c_string str1) 0 \<noteq> 0"
      using h(1) h(2) by metis
    have "i < Stdlib_StringLib.string_length str1"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt; fact h nonzero)
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strcmp_return_wit_1_split_goal_1: "vc.strcmp_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 i
    unfolding Stdlib_StringLib.strcmp_result_def
    apply (rule exI[where x=i])
    using h by auto
  done

lemma proof_of_strcmp_return_wit_2_split_goal_1: "vc.strcmp_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 i
    unfolding Stdlib_StringLib.strcmp_result_def
    apply (rule exI[where x=i])
    using h by auto
  done

lemma proof_of_strncmp_safety_wit_9_split_goal_1: "vc.strncmp_safety_wit_9_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre n_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0 \<le> (2147483647::int)"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strncmp_safety_wit_9_split_goal_2: "vc.strncmp_safety_wit_9_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre n_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "(-2147483648::int) \<le> Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strncmp_safety_wit_10_split_goal_1: "vc.strncmp_safety_wit_10_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre n_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0 \<le> (2147483647::int)"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strncmp_safety_wit_10_split_goal_2: "vc.strncmp_safety_wit_10_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre n_pre i
  proof -
    have b1: "0 \<le> Znth i (Stdlib_StringLib.c_string str1) 0 \<and> Znth i (Stdlib_StringLib.c_string str1) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have b2: "0 \<le> Znth i (Stdlib_StringLib.c_string str2) 0 \<and> Znth i (Stdlib_StringLib.c_string str2) 0 \<le> 127"
      by (rule Stdlib_StringLib.c_string_char_bound; fact h)
    have bound: "(-2147483648::int) \<le> Znth i (Stdlib_StringLib.c_string str1) 0 - Znth i (Stdlib_StringLib.c_string str2) 0"
      using b1 b2 by linarith
    show ?thesis
      using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_strncmp_entail_wit_1_split_goal_1: "vc.strncmp_entail_wit_1_split_goal_1"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strncmp_entail_wit_1_split_goal_2: "vc.strncmp_entail_wit_1_split_goal_2"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strncmp_entail_wit_1_split_goal_3: "vc.strncmp_entail_wit_1_split_goal_3"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strncmp_entail_wit_2_split_goal_1: "vc.strncmp_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
  proof -
    have nonzero: "Znth i (Stdlib_StringLib.c_string str2) 0 \<noteq> 0"
      using h(1) h(2) by metis
    have "i < Stdlib_StringLib.string_length str2"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt; fact h nonzero)
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strncmp_entail_wit_2_split_goal_2: "vc.strncmp_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
  proof -
    have nonzero: "Znth i (Stdlib_StringLib.c_string str1) 0 \<noteq> 0"
      by (fact h(2))
    have "i < Stdlib_StringLib.string_length str1"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt; fact h nonzero)
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strncmp_return_wit_1_split_goal_1: "vc.strncmp_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
    unfolding Stdlib_StringLib.strncmp_result_def
    apply (rule exI[where x=i])
    using h by auto
  done

lemma proof_of_strncmp_return_wit_2_split_goal_1: "vc.strncmp_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
    unfolding Stdlib_StringLib.strncmp_result_def
    apply (rule exI[where x=i])
    using h by auto
  done

lemma proof_of_strncmp_return_wit_3_split_goal_1: "vc.strncmp_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
    unfolding Stdlib_StringLib.strncmp_result_def
    apply (rule exI[where x=i])
    using h by auto
  done

lemma proof_of_strcmp_safety_wit_5 [strcmp_goal_vc_proofs]: "vc.strcmp_safety_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre i
  proof -
    note upper = proof_of_strcmp_safety_wit_5_split_goal_1[rule_format (no_asm), OF h]
    note lower = proof_of_strcmp_safety_wit_5_split_goal_2[rule_format (no_asm), OF h]
    show ?thesis
      using upper lower
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by auto
  qed
  done

lemma proof_of_strcmp_safety_wit_6 [strcmp_goal_vc_proofs]: "vc.strcmp_safety_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre i
  proof -
    note upper = proof_of_strcmp_safety_wit_6_split_goal_1[rule_format (no_asm), OF h]
    note lower = proof_of_strcmp_safety_wit_6_split_goal_2[rule_format (no_asm), OF h]
    show ?thesis
      using upper lower
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by auto
  qed
  done

lemma proof_of_strcmp_entail_wit_1 [strcmp_goal_vc_proofs]: "vc.strcmp_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note s1 = proof_of_strcmp_entail_wit_1_split_goal_1[rule_format (no_asm), OF h]
    note s2 = proof_of_strcmp_entail_wit_1_split_goal_2[rule_format (no_asm), OF h]
    note s3 = proof_of_strcmp_entail_wit_1_split_goal_3[rule_format (no_asm), OF h]
    show ?thesis
      using s1 s2 s3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_strcmp_entail_wit_2 [strcmp_goal_vc_proofs]: "vc.strcmp_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note s1 = proof_of_strcmp_entail_wit_2_split_goal_1[rule_format (no_asm), OF h]
    note s2 = proof_of_strcmp_entail_wit_2_split_goal_2[rule_format (no_asm), OF h]
    show ?thesis
      using s1 s2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_strcmp_return_wit_1 [strcmp_goal_vc_proofs]: "vc.strcmp_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 i
  proof -
    note result = proof_of_strcmp_return_wit_1_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis
      using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_strcmp_return_wit_2 [strcmp_goal_vc_proofs]: "vc.strcmp_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 i
  proof -
    note result = proof_of_strcmp_return_wit_2_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis
      using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_strncmp_safety_wit_9 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_9"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre n_pre i
  proof -
    note upper = proof_of_strncmp_safety_wit_9_split_goal_1[rule_format (no_asm), OF h]
    note lower = proof_of_strncmp_safety_wit_9_split_goal_2[rule_format (no_asm), OF h]
    show ?thesis
      using upper lower
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by auto
  qed
  done

lemma proof_of_strncmp_safety_wit_10 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_10"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 s1_pre s2_pre n_pre i
  proof -
    note upper = proof_of_strncmp_safety_wit_10_split_goal_1[rule_format (no_asm), OF h]
    note lower = proof_of_strncmp_safety_wit_10_split_goal_2[rule_format (no_asm), OF h]
    show ?thesis
      using upper lower
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by auto
  qed
  done

lemma proof_of_strncmp_entail_wit_1 [strcmp_goal_vc_proofs]: "vc.strncmp_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note s1 = proof_of_strncmp_entail_wit_1_split_goal_1[rule_format (no_asm), OF h]
    note s2 = proof_of_strncmp_entail_wit_1_split_goal_2[rule_format (no_asm), OF h]
    note s3 = proof_of_strncmp_entail_wit_1_split_goal_3[rule_format (no_asm), OF h]
    show ?thesis
      using s1 s2 s3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_strncmp_entail_wit_2 [strcmp_goal_vc_proofs]: "vc.strncmp_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note s1 = proof_of_strncmp_entail_wit_2_split_goal_1[rule_format (no_asm), OF h]
    note s2 = proof_of_strncmp_entail_wit_2_split_goal_2[rule_format (no_asm), OF h]
    show ?thesis
      using s1 s2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_strncmp_return_wit_1 [strcmp_goal_vc_proofs]: "vc.strncmp_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
  proof -
    note result = proof_of_strncmp_return_wit_1_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis
      using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_strncmp_return_wit_2 [strcmp_goal_vc_proofs]: "vc.strncmp_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
  proof -
    note result = proof_of_strncmp_return_wit_2_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis
      using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_strncmp_return_wit_3 [strcmp_goal_vc_proofs]: "vc.strncmp_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str1 str2 n_pre i
  proof -
    note result = proof_of_strncmp_return_wit_3_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis
      using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

end

end

