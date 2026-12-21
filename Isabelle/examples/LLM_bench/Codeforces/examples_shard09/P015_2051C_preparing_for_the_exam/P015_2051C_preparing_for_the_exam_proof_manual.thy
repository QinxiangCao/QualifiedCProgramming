theory P015_2051C_preparing_for_the_exam_proof_manual
  imports P015_2051C_preparing_for_the_exam_goal P015_2051C_preparing_for_the_exam_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P015_2051C_preparing_for_the_exam_goal.P015_2051C_preparing_for_the_exam_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  unfolding UnknownPrefixSummary_def
  by (intro allI impI; auto)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  by auto
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_3: "vc.solver_entail_wit_1_split_goal_3"
  by auto
*)

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for missing known flags n m q unknown only
  proof -
    have range: "1 \<le> q \<and> q \<le> n" using H(2,11) by simp
    have bridge: "(known q \<and> Znth q flags 0 \<noteq> 0) \<or> (\<not> known q \<and> Znth q flags 0 = 0)"
      using H(18) range unfolding KnownFlagsBridge_def by (blast 6)
    have nk: "\<not> known q" using bridge H(1) by (blast 6)
    show ?thesis by (rule unknown_prefix_summary_unknown_step__prefix_scan[OF range H(17) nk])
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for missing known flags n m q unknown only
  proof -
    have range: "1 \<le> q \<and> q \<le> n" using H(2,11) by simp
    have bridge: "(known q \<and> Znth q flags 0 \<noteq> 0) \<or> (\<not> known q \<and> Znth q flags 0 = 0)"
      using H(18) range unfolding KnownFlagsBridge_def by (blast 6)
    have k: "known q" using bridge H(1) by (blast 6)
    show ?thesis by (rule unknown_prefix_summary_known_step__prefix_scan[OF range H(17) k])
  qed
  done

lemma proof_of_solver_entail_wit_1 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4
  proof -
    note S0 = proof_of_solver_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for missing known flags n m q unknown only
  proof -
    note S = proof_of_solver_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for missing known flags n m q unknown only
  proof -
    note S = proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_3 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for missing known flags n m q unknown only
  proof -
    have qeq: "q = n + 1" using h(1,11) by linarith
    have bound: "unknown \<le> n" using h(13) qeq by linarith
    have len: "0 \<le> Zlength missing" using h(5,9) by linarith
    have summary: "P015_2051C_preparing_for_the_exam_lib.UnknownPrefixSummary n known (n+1) unknown only"
      using h(16) qeq by simp
    have prefix: "P015_2051C_preparing_for_the_exam_lib.ResultPrefix n missing known 0 [] []"
      by (simp add: P015_2051C_preparing_for_the_exam_lib.ResultPrefix_def
          P015_2051C_preparing_for_the_exam_lib.Spec_def sublist_def)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def DerivedNamesSig.truep_def
      using bound len summary prefix by auto
  qed
  done

lemma proof_of_solver_entail_wit_4_1 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_4_1"
  apply (rule disjI2)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def DerivedNamesSig.truep_def mem_Collect_eq
  apply (intro allI impI)
  subgoal premises H for missing known flags n m out bytes i unknown only heap
  proof -
    have range: "0 \<le> i \<and> i < Zlength missing" using H by linarith
    have bounds: "0 \<le> i + 1 \<and> i + 1 \<le> Zlength missing" using H by linarith
    have step: "ResultPrefix n missing known (i+1) (out @ [1]) (bytes @ [49])"
      by (rule result_prefix_accept_only__result_steps[OF range]; fact H)
    show ?thesis
      apply (rule exI[where x="out @ [1]"])
      using bounds step H by auto
  qed
  done

lemma proof_of_solver_entail_wit_4_2 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_4_2"
  apply (rule disjI2)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def DerivedNamesSig.truep_def mem_Collect_eq
  apply (intro allI impI)
  subgoal premises H for missing known flags n m out bytes i unknown only heap
  proof -
    have range: "0 \<le> i \<and> i < Zlength missing" using H by linarith
    have bounds: "0 \<le> i + 1 \<and> i + 1 \<le> Zlength missing" using H by linarith
    have step: "ResultPrefix n missing known (i+1) (out @ [1]) (bytes @ [49])"
      by (rule result_prefix_accept_all_known__result_steps[OF range]; fact H)
    show ?thesis
      apply (rule exI[where x="out @ [1]"])
      using bounds step H by auto
  qed
  done

lemma proof_of_solver_entail_wit_4_3 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_4_3"
  apply (rule disjI2)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def DerivedNamesSig.truep_def mem_Collect_eq
  apply (intro allI impI)
  subgoal premises H for missing known flags n m out bytes i unknown only heap
  proof -
    have range: "0 \<le> i \<and> i < Zlength missing" using H by linarith
    have bounds: "0 \<le> i + 1 \<and> i + 1 \<le> Zlength missing" using H by linarith
    have many: "2 \<le> unknown" using H by presburger
    have step: "ResultPrefix n missing known (i+1) (out @ [0]) (bytes @ [48])"
      by (rule result_prefix_reject_many_unknown__result_steps[OF range many]; fact H)
    show ?thesis
      apply (rule exI[where x="out @ [0]"])
      using bounds step H by auto
  qed
  done

lemma proof_of_solver_entail_wit_4_4 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_entail_wit_4_4"
  apply (rule disjI2)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def DerivedNamesSig.truep_def mem_Collect_eq
  apply (intro allI impI)
  subgoal premises H for missing known flags n m out bytes i unknown only heap
  proof -
    have range: "0 \<le> i \<and> i < Zlength missing" using H by linarith
    have bounds: "0 \<le> i + 1 \<and> i + 1 \<le> Zlength missing" using H by linarith
    have step: "ResultPrefix n missing known (i+1) (out @ [0]) (bytes @ [48])"
      by (rule result_prefix_reject_other__result_steps[OF range]; fact H)
    show ?thesis
      apply (rule exI[where x="out @ [0]"])
      using bounds step H by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P015_2051C_preparing_for_the_exam_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for missing known flags n m res out bytes i unknown only
  proof -
    have eq: "i = m" using h(1) h(11) by linarith
    have len: "i = Zlength missing" using eq h(9) by simp
    have finish: "P015_2051C_preparing_for_the_exam_lib.Spec n missing known out \<and>
      P015_2051C_preparing_for_the_exam_lib.ResultStringBridge out (bytes @ [0])"
      by (rule P015_2051C_preparing_for_the_exam_lib.result_prefix_finish__final_result[OF len h(17)])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x=out])
      apply (rule exI[where x="bytes @ [0]"])
      using finish eq by auto
  qed
  done

end

end

