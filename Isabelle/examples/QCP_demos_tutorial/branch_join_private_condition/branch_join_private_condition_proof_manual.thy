theory branch_join_private_condition_proof_manual
  imports branch_join_private_condition_goal branch_join_private_condition_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: branch_join_private_condition_goal.branch_join_private_condition_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_f_entail_wit_1_1_split_goal_1: "vc.f_entail_wit_1_1_split_goal_1"
  proof (intro allI impI)
  fix x_pre :: int
  assume h_rem: "zrem x_pre 2 = 0" and h_pos: "x_pre > 0"
    and h_bound: "x_pre <= 715827882"
  have h_nonneg: "0 <= x_pre" using h_pos by linarith
  have h_mod: "x_pre mod 2 = 0"
    using h_rem smod_mod_positive[OF h_nonneg, of 2]
    by (simp add: zrem_def)
  have h_quot: "zquot x_pre 2 = x_pre div 2"
    by (rule zquot_pos_pos[OF h_nonneg]) simp
  show "zquot x_pre 2 = step x_pre"
    using h_mod h_quot by (simp add: step_def even_iff_mod_2_eq_zero)
qed

lemma proof_of_f_entail_wit_1_2_split_goal_1: "vc.f_entail_wit_1_2_split_goal_1"
  proof (intro allI impI)
  fix x_pre :: int
  assume h_rem: "zrem x_pre 2 ~= 0" and h_pos: "x_pre > 0"
    and h_bound: "x_pre <= 715827882"
  have h_nonneg: "0 <= x_pre" using h_pos by linarith
  have h_mod: "x_pre mod 2 ~= 0"
    using h_rem smod_mod_positive[OF h_nonneg, of 2]
    by (simp add: zrem_def)
  show "3 * x_pre + 1 = step x_pre"
    using h_mod by (simp add: step_def even_iff_mod_2_eq_zero)
qed

lemma proof_of_f_entail_wit_1_1 [branch_join_private_condition_goal_vc_proofs]: "vc.f_entail_wit_1_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x_pre
  proof -
  have h_eq: "zquot x_pre 2 = step x_pre"
    using proof_of_f_entail_wit_1_1_split_goal_1[rule_format, OF h(1) h(2) h(3)] .
  show ?thesis
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def mem_Collect_eq h_eq HOL.simp_thms;
        intro allI impI; elim conjE; assumption)
  qed
  done

lemma proof_of_f_entail_wit_1_2 [branch_join_private_condition_goal_vc_proofs]: "vc.f_entail_wit_1_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x_pre
  proof -
  have h_eq: "3 * x_pre + 1 = step x_pre"
    using proof_of_f_entail_wit_1_2_split_goal_1[rule_format, OF h(1) h(2) h(3)] .
  show ?thesis
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def mem_Collect_eq h_eq HOL.simp_thms;
        intro allI impI; elim conjE; assumption)
  qed
  done

end

end
