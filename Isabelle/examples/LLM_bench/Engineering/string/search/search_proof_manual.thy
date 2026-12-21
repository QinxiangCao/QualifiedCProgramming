theory search_proof_manual
  imports search_goal search_proof_auto "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: search_goal.search_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma selected_size_char:
  "sizeof_for_arch CArch.Arch32.ptr_size search_c_program.ProgramCEnv FET_char = 1"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_memchr_entail_wit_1_split_goal_1: "vc.memchr_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_memchr_return_wit_1_split_goal_1: "vc.memchr_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for bytes s c n i
  proof -
    have eq: "i = n" using h(1,9) by linarith
    show ?thesis using h(10) eq
      by (auto simp only: Stdlib_StringLib.memchr_result_def)
  qed
  done

lemma proof_of_memchr_return_wit_2_split_goal_1: "vc.memchr_return_wit_2_split_goal_1"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for bytes s c n i
  proof -
    show ?thesis
      unfolding Stdlib_StringLib.memchr_result_def
      apply (rule disjI1)
      apply (rule exI[where x=i])
      using h(1,2,9,11)
      by (simp add: mult_1_right)
  qed
  done

lemma proof_of_strchr_entail_wit_1_split_goal_1: "vc.strchr_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_strchr_entail_wit_1_split_goal_2: "vc.strchr_entail_wit_1_split_goal_2"
  using Stdlib_StringLib.string_length_nonneg by auto

lemma proof_of_strchr_entail_wit_2_split_goal_1: "vc.strchr_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for str c i k
  proof (cases "k = i")
    case True
    have lt: "i < Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF H(7,8,2)])
    show ?thesis using H(1) True Stdlib_StringLib.c_string_Znth_inside[OF H(7) lt, where d=0] by simp
  next
    case False
    have B: "0 \<le> k \<and> k < i" using H(10) False by linarith
    show ?thesis by (rule H(9)[THEN spec, THEN mp, OF B])
  qed
  done

lemma proof_of_strchr_entail_wit_2_split_goal_2: "vc.strchr_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for str c i
  proof -
    have lt: "i < Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF h(7,8,2)])
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strchr_return_wit_1_split_goal_1: "vc.strchr_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str s c i
  proof -
    have end_index: "i = Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_zero_index_eq_length[OF h(3,7,8,2)])
    have prefix: "\<forall>k. 0 \<le> k \<and> k < Stdlib_StringLib.string_length str \<longrightarrow> Znth k str 0 \<noteq> c"
      using h(9) end_index by simp
    show ?thesis unfolding Stdlib_StringLib.strchr_result_def
      using prefix h(1) by blast
  qed
  done

lemma proof_of_strchr_return_wit_2_split_goal_1: "vc.strchr_return_wit_2_split_goal_1"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for str s c i
  proof -
    have end_index: "i = Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_zero_index_eq_length[OF h(3,7,8,2)])
    have prefix: "\<forall>k. 0 \<le> k \<and> k < Stdlib_StringLib.string_length str \<longrightarrow> Znth k str 0 \<noteq> 0"
      using h(9) end_index h(1) by simp
    show ?thesis unfolding Stdlib_StringLib.strchr_result_def
      using prefix end_index by (auto simp: mult_1_right)
  qed
  done

lemma proof_of_strchr_return_wit_3_split_goal_1: "vc.strchr_return_wit_3_split_goal_1"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for str s c i
  proof -
    have less: "i < Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF h(7,8,2)])
    have read_eq: "Znth i str 0 = c"
      using Stdlib_StringLib.c_string_Znth_inside[OF h(7) less, where d=0] h(1) by simp
    show ?thesis unfolding Stdlib_StringLib.strchr_result_def
      apply (rule disjI1)
      apply (rule exI[where x=i])
      using h(7,9) less read_eq by (simp add: mult_1_right)
  qed
  done

lemma proof_of_memchr_entail_wit_1 [search_goal_vc_proofs]: "vc.memchr_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bytes c n
  proof -
    note S = proof_of_memchr_entail_wit_1_split_goal_1[
      THEN spec[where x=bytes], THEN spec[where x=c], THEN spec[where x=n]]
    show ?thesis using S h
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_memchr_return_wit_1 [search_goal_vc_proofs]: "vc.memchr_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bytes s c n i
  proof -
    have result: "Stdlib_StringLib.memchr_result bytes c n 0 s"
      by (rule proof_of_memchr_return_wit_1_split_goal_1[rule_format (no_asm)]; (fact h)+)
    show ?thesis
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def mem_Collect_eq result HOL.simp_thms)
  qed
  done

lemma proof_of_memchr_return_wit_2 [search_goal_vc_proofs]: "vc.memchr_return_wit_2"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bytes s c n i
  proof -
    have result: "Stdlib_StringLib.memchr_result bytes c n (s + i) s"
      by (rule proof_of_memchr_return_wit_2_split_goal_1[unfolded selected_size_char, simplified mult_1_right, rule_format (no_asm)]; (fact h)+)
    show ?thesis
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def mem_Collect_eq result HOL.simp_thms
          mult_1_right)
  qed
  done

lemma proof_of_strchr_entail_wit_1 [search_goal_vc_proofs]: "vc.strchr_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str c
  proof -
    note S = proof_of_strchr_entail_wit_1_split_goal_1[
      THEN spec[where x=str], THEN spec[where x=c]]
    note B = proof_of_strchr_entail_wit_1_split_goal_2[
      THEN spec[where x=str], THEN spec[where x=c]]
    show ?thesis using S B h
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_strchr_entail_wit_2 [search_goal_vc_proofs]: "vc.strchr_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2
  proof -
    note S0 = proof_of_strchr_entail_wit_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    note S1 = proof_of_strchr_entail_wit_2_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_strchr_return_wit_1 [search_goal_vc_proofs]: "vc.strchr_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str s c i
  proof -
    have result: "Stdlib_StringLib.strchr_result str c 0 s"
      by (rule proof_of_strchr_return_wit_1_split_goal_1[rule_format (no_asm), OF h])
    show ?thesis using result
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strchr_return_wit_2 [search_goal_vc_proofs]: "vc.strchr_return_wit_2"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str s c i
  proof -
    note result = proof_of_strchr_return_wit_2_split_goal_1[unfolded selected_size_char, rule_format (no_asm), OF h]
    show ?thesis using result
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strchr_return_wit_3 [search_goal_vc_proofs]: "vc.strchr_return_wit_3"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for str s c i
  proof -
    note result = proof_of_strchr_return_wit_3_split_goal_1[unfolded selected_size_char, rule_format (no_asm), OF h]
    show ?thesis using result
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
