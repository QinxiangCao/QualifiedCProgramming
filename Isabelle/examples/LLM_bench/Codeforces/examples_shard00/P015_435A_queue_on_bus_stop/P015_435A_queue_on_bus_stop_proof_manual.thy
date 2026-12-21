theory P015_435A_queue_on_bus_stop_proof_manual
  imports P015_435A_queue_on_bus_stop_goal P015_435A_queue_on_bus_stop_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P015_435A_queue_on_bus_stop_goal.P015_435A_queue_on_bus_stop_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (simp add: sublist_same__greedy_transitions GreedyPrefixState_def)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  by blast
*)

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for groups n cap i buses used
  proof -
    have idx: "0 \<le> i \<and> i < Zlength groups" using h(2,8,9) by simp
    have element: "1 \<le> Znth i groups 0 \<and> Znth i groups 0 \<le> cap"
      using h(7) idx by blast
    show ?thesis using greedy_prefix_state_overflow_step__greedy_transitions[OF idx element h(1) h(15)] by simp
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for groups n cap i buses used
  proof -
    have idx: "0 \<le> i \<and> i < Zlength groups" using h(2,8,9) by simp
    have element: "1 \<le> Znth i groups 0 \<and> Znth i groups 0 \<le> cap"
      using h(7) idx by blast
    show ?thesis by (rule greedy_prefix_state_fit_step__greedy_transitions[OF idx element h(1) h(15)])
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for groups n capacity i buses used
  proof -
    have ieq: "i = Zlength groups" using h(1,7,9) by linarith
    have slice: "sublist 0 i groups = groups"
      unfolding ieq by (simp add: sublist_def Zlength_def)
    have nonempty: "groups \<noteq> []" using h(2) by auto
    have state: "GreedyPrefixState groups capacity buses used"
      using h(14) slice by simp
    obtain cuts where greedy: "GreedyBusLoading groups capacity cuts"
      and count: "Zlength cuts = buses + 1"
      using state nonempty unfolding GreedyPrefixState_def by auto
    have optimum: "MaxMin.min_value_of_subset (\<le>)
      (ValidBusLoading groups capacity)
      (\<lambda>candidate. Zlength candidate - 1) (Zlength cuts - 1)"
      by (rule greedy_bus_loading_optimal_positive__final_result[OF h(6) greedy])
    show ?thesis using optimum count unfolding Spec_def by simp
  qed
  done

lemma proof_of_solver_entail_wit_1 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2
  proof -
    note S0 = proof_of_solver_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note step = proof_of_solver_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note step = proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for groups n capacity i buses used
  proof -
    have spec: "Spec capacity groups buses"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm)]) (fact h)+
    show ?thesis using spec
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

end

end

