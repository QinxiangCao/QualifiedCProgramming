theory P003_1438A_specific_tastes_of_andre_proof_manual
  imports P003_1438A_specific_tastes_of_andre_goal P003_1438A_specific_tastes_of_andre_proof_auto

  P003_1438A_specific_tastes_of_andre_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P003_1438A_specific_tastes_of_andre_goal.P003_1438A_specific_tastes_of_andre_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  unfolding Zlength_def by simp

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for n written i
    by (rule append_one__andre_migration[OF H(6) H(7)])
  done

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  unfolding Zlength_def by simp

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for n_pre written i
  proof -
    have ieq: "i = n_pre" using h by linarith
    have nonneg: "0 \<le> n_pre" using h by linarith
    have len: "Zlength written = n_pre" using h ieq by simp
    have ones: "\<forall>k. 0 \<le> k \<and> k < n_pre \<longrightarrow> Znth k written 0 = 1"
      using h(7) ieq by simp
    show ?thesis by (rule perfect_ones__result[OF nonneg len ones])
  qed
  done

lemma proof_of_solver_entail_wit_1 [P003_1438A_specific_tastes_of_andre_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n_pre
  proof -
    note S = proof_of_solver_entail_wit_1_split_goal_1[THEN spec, of n_pre]
    have P: "\<forall>k::int. 0 \<le> k \<and> k < 0 \<longrightarrow> Znth k ([]::int list) 0 = 1"
      by (rule mp[OF mp[OF S H(1)] H(2)])
    have L: "Zlength ([]::int list) = 0"
      using proof_of_solver_entail_wit_1_split_goal_2[rule_format, OF H] .
    show ?thesis
      using P L unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_2 [P003_1438A_specific_tastes_of_andre_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n_pre written_2 i
  proof -
    note S1 = spec[OF proof_of_solver_entail_wit_2_split_goal_2, where x=n_pre]
    note S2 = spec[OF S1, where x=written_2]
    note S3 = spec[OF S2, where x=i]
    note T1 = mp[OF S3 H(1)]
    note T2 = mp[OF T1 H(2)]
    note T3 = mp[OF T2 H(3)]
    note T4 = mp[OF T3 H(4)]
    note T5 = mp[OF T4 H(5)]
    note T6 = mp[OF T5 H(6)]
    have L: "Zlength (written_2 @ [1]) = i + 1"
      by (rule mp[OF T6 H(7)])
    have ones: "\<forall>k. 0 \<le> k \<and> k < i + 1 \<longrightarrow> Znth k (written_2 @ [1]) 0 = 1"
      by (rule append_one__andre_migration[OF H(6) H(7)])
    show ?thesis
      using L ones unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P003_1438A_specific_tastes_of_andre_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n_pre written i
  proof -
    note split = proof_of_solver_return_wit_1_split_goal_1[THEN spec, of n_pre,
      THEN spec, of written, THEN spec, of i]
    have result: "P003_1438A_specific_tastes_of_andre_lib.Spec n_pre written"
      using split h by (elim impE) assumption+
    show ?thesis
      using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by simp
  qed
  done

end

end
