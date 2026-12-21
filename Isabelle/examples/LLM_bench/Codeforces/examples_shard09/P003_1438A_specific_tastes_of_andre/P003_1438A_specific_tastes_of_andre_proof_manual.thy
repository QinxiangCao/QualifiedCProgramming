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
  apply (intro allI impI)
  subgoal premises H for n xs i k
  proof (cases "k = i")
    case True
    have pos: "k = Zlength xs" using True H(6) by simp
    show ?thesis unfolding pos by (simp add: Positional.Znth_def nth_append)
  next
    case False
    have b: "0 \<le> k \<and> k < i" using H(8) False by linarith
    have prev: "Znth k xs 0 = 1" by (rule H(7)[THEN spec, THEN mp, OF b])
    have keep: "Znth k (xs @ [1]) 0 = Znth k xs 0"
      by (rule app_Znth1; use H(6) b in linarith)
    show ?thesis using keep prev by simp
  qed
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
  subgoal premises H for arg0 arg1 arg2
  proof -
    note S0 = proof_of_solver_entail_wit_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)]]
    note S1 = proof_of_solver_entail_wit_2_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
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

