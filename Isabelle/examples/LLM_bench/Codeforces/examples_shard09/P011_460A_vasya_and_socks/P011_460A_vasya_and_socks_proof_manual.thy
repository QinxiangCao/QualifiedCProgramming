theory P011_460A_vasya_and_socks_proof_manual
  imports P011_460A_vasya_and_socks_goal P011_460A_vasya_and_socks_proof_auto

  P011_460A_vasya_and_socks_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P011_460A_vasya_and_socks_goal.P011_460A_vasya_and_socks_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (intro allI impI; linarith)

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  by (simp add: zquot_def)

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n d
  proof (cases "d \<le> days")
    case True
    have range: "1 \<le> d \<and> d \<le> days" using True h(13) by simp
    show ?thesis by (rule mp[OF h(12)[THEN spec, where x=d] range])
  next
    case False
    have eq: "d - 1 = days" using False h(13) by linarith
    show ?thesis unfolding eq using h(2) h(11) by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_1_split_goal_2: "vc.solver_entail_wit_2_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n
  proof -
    have q: "zquot (days+1) m_pre = zquot days m_pre + 1"
      using quotient_successor__transitions[OF h(7) h(5)] h(1) by simp
    show ?thesis using q by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_1_split_goal_3: "vc.solver_entail_wit_2_1_split_goal_3"
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n
  proof -
    have "days < 200"
      using positive_balance_day_bound__transitions[OF h(7) h(5) h(4)] h(2) h(11) by linarith
    then show ?thesis by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n d
  proof (cases "d \<le> days")
    case True
    have range: "1 \<le> d \<and> d \<le> days" using True h(13) by simp
    show ?thesis by (rule mp[OF h(12)[THEN spec, where x=d] range])
  next
    case False
    have eq: "d - 1 = days" using False h(13) by linarith
    show ?thesis unfolding eq using h(2) h(11) by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_2: "vc.solver_entail_wit_2_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n
  proof -
    have q: "zquot (days+1) m_pre = zquot days m_pre"
      using quotient_successor__transitions[OF h(7) h(5)] h(1) by simp
    show ?thesis using q by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_3: "vc.solver_entail_wit_2_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n
  proof -
    have "days < 200"
      using positive_balance_day_bound__transitions[OF h(7) h(5) h(4)] h(2) h(11) by linarith
    then show ?thesis by linarith
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix n_pre m_pre n days :: int
  assume finish: "n \<le> 0" and initial: "1 \<le> n_pre"
    and initial_upper: "n_pre \<le> 100" and period: "2 \<le> m_pre"
    and period_upper: "m_pre \<le> 100" and days_nonnegative: "0 \<le> days"
    and days_upper: "days \<le> 200" and stock_nonnegative: "0 \<le> n"
    and stock_upper: "n \<le> 100"
    and stock: "n = n_pre + zquot days m_pre - days"
    and earlier: "\<forall>d::int. (1 \<le> d \<and> d \<le> days) \<longrightarrow>
      0 < n_pre + zquot (d - 1) m_pre - (d - 1)"
  have stock_zero: "n = 0" using finish stock_nonnegative by linarith
  have days_positive: "0 < days"
  proof (rule ccontr)
    assume "\<not> 0 < days"
    then have days_zero: "days = 0" using days_nonnegative by linarith
    have "n = n_pre" using stock days_zero by (simp add: zquot_def signed_divide_int_def)
    then show False using stock_zero initial by linarith
  qed
  have quotient: "zquot days m_pre = days div m_pre"
    by (rule zquot_pos_pos[OF days_nonnegative]) (use period in linarith)
  have prior_days: "\<forall>d::int. (1 \<le> d \<and> d \<le> days) \<longrightarrow>
      0 < n_pre + (d - 1) div m_pre - (d - 1)"
  proof (intro allI impI)
    fix d :: int
    assume range: "1 \<le> d \<and> d \<le> days"
    have positive: "0 < n_pre + zquot (d - 1) m_pre - (d - 1)"
      by (rule mp[OF earlier[THEN spec, where x=d] range])
    have previous_quotient: "zquot (d - 1) m_pre = (d - 1) div m_pre"
      by (rule zquot_pos_pos) (use range period in linarith)+
    show "0 < n_pre + (d - 1) div m_pre - (d - 1)"
      using positive previous_quotient by simp
  qed
  show "Spec n_pre m_pre days"
    unfolding P011_460A_vasya_and_socks_lib.Spec_def
    using days_positive prior_days stock stock_zero quotient by simp
qed

lemma proof_of_solver_entail_wit_1 [P011_460A_vasya_and_socks_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre
  proof -
    note p1 = proof_of_solver_entail_wit_1_split_goal_1[THEN spec, of n_pre, THEN spec, of m_pre, THEN mp, OF h(1), THEN mp, OF h(2), THEN mp, OF h(3), THEN mp, OF h(4)]
    note p2 = proof_of_solver_entail_wit_1_split_goal_2[THEN spec, of n_pre, THEN spec, of m_pre, THEN mp, OF h(1), THEN mp, OF h(2), THEN mp, OF h(3), THEN mp, OF h(4)]
    show ?thesis using p1 p2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P011_460A_vasya_and_socks_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n
  proof -
    note p1 = proof_of_solver_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF h]
    note p2 = proof_of_solver_entail_wit_2_1_split_goal_2[rule_format (no_asm), OF h]
    note p3 = proof_of_solver_entail_wit_2_1_split_goal_3[rule_format (no_asm), OF h]
    show ?thesis using p1 p2 p3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P011_460A_vasya_and_socks_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n
  proof -
    note p1 = proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF h]
    note p2 = proof_of_solver_entail_wit_2_2_split_goal_2[rule_format (no_asm), OF h]
    note p3 = proof_of_solver_entail_wit_2_2_split_goal_3[rule_format (no_asm), OF h]
    show ?thesis using p1 p2 p3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P011_460A_vasya_and_socks_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n_pre m_pre days n
  proof -
    have sp_final: "Spec n_pre m_pre days"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format(no_asm), OF h])
    show ?thesis using sp_final
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

end

end
