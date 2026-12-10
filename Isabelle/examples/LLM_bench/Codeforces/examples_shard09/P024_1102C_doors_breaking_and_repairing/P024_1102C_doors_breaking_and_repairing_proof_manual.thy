theory P024_1102C_doors_breaking_and_repairing_proof_manual
  imports P024_1102C_doors_breaking_and_repairing_goal P024_1102C_doors_breaking_and_repairing_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P024_1102C_doors_breaking_and_repairing_goal.P024_1102C_doors_breaking_and_repairing_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (simp only: weak_door_count_empty__count_transitions; simp)

lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (durability::(int list)) (n_pre::int) (x_pre::int) (y_pre::int).
      ((x_pre <= y_pre) \<longrightarrow>
      (1 <= x_pre) \<longrightarrow>
      (x_pre <= 100000) \<longrightarrow>
      (1 <= y_pre) \<longrightarrow>
      (y_pre <= 100000) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((1 <= (Znth i durability 0)) & ((Znth i durability 0) <= 100000)))) \<longrightarrow>
      (n_pre = (Zlength durability)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n_pre)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000))))))"
  by blast

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for durability n_pre x_pre y_pre i cnt
  proof -
    have I: "0 \<le> i \<and> i < Zlength durability" using H(2,10,12) by linarith
    note E = weak_door_count_sublist_succ_le__count_transitions[OF I H(1)]
    show ?thesis using E H(16) by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for durability n_pre x_pre y_pre i cnt
  proof -
    have I: "0 \<le> i \<and> i < Zlength durability" using H(2,10,12) by linarith
    note E = weak_door_count_sublist_succ_gt__count_transitions[OF I H(1)]
    show ?thesis using E H(16) by linarith
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for durability n_pre x_pre y_pre i cnt
  proof -
    have I: "i = Zlength durability" using H(1,9,12) by linarith
    have C: "cnt = WeakDoorCount x_pre durability"
      using H(15) by (simp only: I weak_door_count_sublist_full__return_specs)
    have N: "0 \<le> cnt + 1" using H(13) by linarith
    have Q: "zquot (cnt + 1) 2 = (cnt + 1) div 2"
      by (rule zquot_pos_pos[OF N]) simp
    show ?thesis using H(10) C Q by (simp add: Spec_def)
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  by (intro allI impI) (simp add: Spec_def)

lemma proof_of_solver_entail_wit_1 [P024_1102C_doors_breaking_and_repairing_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S1
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P024_1102C_doors_breaking_and_repairing_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for durability n_pre x_pre y_pre i cnt
  proof -
    have E: "cnt + 1 = WeakDoorCount x_pre (sublist 0 (i+1) durability)"
      using proof_of_solver_entail_wit_2_1_split_goal_1[THEN spec[where x=durability], THEN spec[where x=n_pre], THEN spec[where x=x_pre], THEN spec[where x=y_pre], THEN spec[where x=i], THEN spec[where x=cnt]] H by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using E by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P024_1102C_doors_breaking_and_repairing_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for durability n_pre x_pre y_pre i cnt
  proof -
    have E: "cnt = WeakDoorCount x_pre (sublist 0 (i+1) durability)"
      using proof_of_solver_entail_wit_2_2_split_goal_1[THEN spec[where x=durability], THEN spec[where x=n_pre], THEN spec[where x=x_pre], THEN spec[where x=y_pre], THEN spec[where x=i], THEN spec[where x=cnt]] H by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using E by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P024_1102C_doors_breaking_and_repairing_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for durability n_pre x_pre y_pre i cnt
  proof -
    have S: "Spec x_pre y_pre durability ((cnt + 1) \<div> 2)"
      using proof_of_solver_return_wit_1_split_goal_1
        [THEN spec, of durability, THEN spec, of n_pre, THEN spec, of x_pre,
         THEN spec, of y_pre, THEN spec, of i, THEN spec, of cnt] H
      by blast
    show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def S)
  qed
  done

lemma proof_of_solver_return_wit_2 [P024_1102C_doors_breaking_and_repairing_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for durability n_pre x_pre y_pre
  proof -
    have S: "Spec x_pre y_pre durability n_pre"
      using proof_of_solver_return_wit_2_split_goal_1
        [THEN spec, of durability, THEN spec, of n_pre, THEN spec, of x_pre,
         THEN spec, of y_pre] H
      by blast
    show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def S)
  qed
  done

end

end
