theory P023_765B_code_obfuscation_proof_manual
  imports P023_765B_code_obfuscation_goal P023_765B_code_obfuscation_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P023_765B_code_obfuscation_goal.P023_765B_code_obfuscation_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (intro allI impI; rule obfuscation_prefix_init__initialization; assumption)

lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122))))))"
  by (blast)

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  proof -
  show ?thesis
    apply (intro allI impI)
    subgoal premises H for "text" i nxt
    proof -
      have IL: "i < Zlength text"
        by (rule app_zero_nonzero_index_lt_length__prefix_transitions; use H in auto)
      have A: "Znth i (text @ [0]) 0 = Znth i text 0"
        using H IL by (simp add: app_Znth1)
      show ?thesis
        by (rule obfuscation_prefix_step_equal_increment__prefix_transitions; use H IL A in auto)
    qed
    done
  qed

lemma proof_of_solver_entail_wit_2_1_split_goal_2: "vc.solver_entail_wit_2_1_split_goal_2"
  proof -
  show ?thesis
    apply (intro allI impI)
    subgoal premises H for "text" i nxt
    proof -
      have "i < Zlength text"
        by (rule app_zero_nonzero_index_lt_length__prefix_transitions; use H in auto)
      then show ?thesis by linarith
    qed
    done
  qed

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  proof -
  show ?thesis
    apply (intro allI impI)
    subgoal premises H for "text" i nxt
    proof -
      have IL: "i < Zlength text"
        by (rule app_zero_nonzero_index_lt_length__prefix_transitions; use H in auto)
      have A: "Znth i (text @ [0]) 0 = Znth i text 0"
        using H IL by (simp add: app_Znth1)
      show ?thesis
        by (rule obfuscation_prefix_step_below__prefix_transitions; use H IL A in auto)
    qed
    done
  qed

lemma proof_of_solver_entail_wit_2_2_split_goal_2: "vc.solver_entail_wit_2_2_split_goal_2"
  proof -
  show ?thesis
    apply (intro allI impI)
    subgoal premises H for "text" i nxt
    proof -
      have "i < Zlength text"
        by (rule app_zero_nonzero_index_lt_length__prefix_transitions; use H in auto)
      then show ?thesis by linarith
    qed
    done
  qed

lemma proof_of_solver_entail_wit_2_3_split_goal_1: "vc.solver_entail_wit_2_3_split_goal_1"
  proof -
  show ?thesis
    apply (intro allI impI)
    subgoal premises H for "text" i nxt
    proof -
      have IL: "i < Zlength text"
        by (rule app_zero_nonzero_index_lt_length__prefix_transitions; use H in auto)
      have A: "Znth i (text @ [0]) 0 = Znth i text 0"
        using H IL by (simp add: app_Znth1)
      show ?thesis
        by (rule obfuscation_prefix_step_max__prefix_transitions; use H IL A in auto)
    qed
    done
  qed

lemma proof_of_solver_entail_wit_2_3_split_goal_2: "vc.solver_entail_wit_2_3_split_goal_2"
  proof -
  show ?thesis
    apply (intro allI impI)
    subgoal premises H for "text" i nxt
    proof -
      have "i < Zlength text"
        by (rule app_zero_nonzero_index_lt_length__prefix_transitions; use H in auto)
      then show ?thesis by linarith
    qed
    done
  qed

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  proof -
  show ?thesis
    apply (intro allI impI)
  subgoal premises H for "text" i "next"
  proof -
    have B: "\<forall>k. 0 \<le> k \<and> k < Zlength text \<longrightarrow> 97 \<le> Znth k text 0 \<and> Znth k text 0 \<le> 122"
      using H by blast
    have L: "\<forall>k. 0 \<le> k \<and> k < Zlength text \<longrightarrow> 97 \<le> Znth k text 0"
      using B by blast
    have I: "i = Zlength text"
      by (rule app_zero_terminator_index_eq_length__final_results[OF L]; use H in auto)
    show ?thesis
      by (rule obfuscation_prefix_success_spec__final_results[OF B]; use H I in auto)
  qed
  done
qed

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  proof -
  show ?thesis
    apply (intro allI impI)
  subgoal premises H for "text" i "next"
  proof -
    have G: "Znth i (text @ [0]) 0 > next" using H by blast
    have B: "\<forall>k. 0 \<le> k \<and> k < Zlength text \<longrightarrow> 97 \<le> Znth k text 0 \<and> Znth k text 0 \<le> 122"
      using H by blast
    show ?thesis
      by (rule obfuscation_prefix_failure_spec__final_results[OF G B]; use H in auto)
  qed
  done
qed

lemma proof_of_solver_entail_wit_1 [P023_765B_code_obfuscation_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H
      using proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
    done

lemma proof_of_solver_entail_wit_2_1 [P023_765B_code_obfuscation_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H
      using proof_of_solver_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF H]
        proof_of_solver_entail_wit_2_1_split_goal_2[rule_format (no_asm), OF H]
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
    done

lemma proof_of_solver_entail_wit_2_2 [P023_765B_code_obfuscation_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H
      using proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF H]
        proof_of_solver_entail_wit_2_2_split_goal_2[rule_format (no_asm), OF H]
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
    done

lemma proof_of_solver_entail_wit_2_3 [P023_765B_code_obfuscation_goal_vc_proofs]: "vc.solver_entail_wit_2_3"
  apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H
      using proof_of_solver_entail_wit_2_3_split_goal_1[rule_format (no_asm), OF H]
        proof_of_solver_entail_wit_2_3_split_goal_2[rule_format (no_asm), OF H]
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
    done

lemma proof_of_solver_return_wit_1 [P023_765B_code_obfuscation_goal_vc_proofs]: "vc.solver_return_wit_1"
  proof -
  show ?thesis
    apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for "text" i "next"
  proof -
    have S: "Spec text 1"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm)]; fact H)
    show ?thesis
      using S unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
qed

lemma proof_of_solver_return_wit_2 [P023_765B_code_obfuscation_goal_vc_proofs]: "vc.solver_return_wit_2"
  proof -
  show ?thesis
    apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for "text" i "next"
  proof -
    have S: "Spec text 0"
      by (rule proof_of_solver_return_wit_2_split_goal_1[rule_format (no_asm)]; fact H)
    show ?thesis
      using S unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
qed

end

end
