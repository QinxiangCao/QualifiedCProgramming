theory P029_817A_treasure_hunt_proof_manual
  imports P029_817A_treasure_hunt_goal P029_817A_treasure_hunt_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P029_817A_treasure_hunt_goal.P029_817A_treasure_hunt_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  by (auto simp: P029_817A_treasure_hunt_lib.AbsDiff_def)

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  by (auto simp: P029_817A_treasure_hunt_lib.AbsDiff_def)

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  unfolding P029_817A_treasure_hunt_lib.Spec_def P029_817A_treasure_hunt_lib.Reachable_def
  by auto

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  unfolding P029_817A_treasure_hunt_lib.Spec_def P029_817A_treasure_hunt_lib.Reachable_def
  by auto

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  unfolding P029_817A_treasure_hunt_lib.Spec_def P029_817A_treasure_hunt_lib.Reachable_def
  by auto

lemma proof_of_solver_return_wit_4_split_goal_1: "vc.solver_return_wit_4_split_goal_1"
  unfolding P029_817A_treasure_hunt_lib.Spec_def P029_817A_treasure_hunt_lib.Reachable_def
  by auto

lemma proof_of_solver_entail_wit_1_1 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_entail_wit_1_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have eq: "x1 - x2 = AbsDiff x1 x2"
      using pre(1) by (simp add: P029_817A_treasure_hunt_lib.AbsDiff_def)
    show ?thesis using pre eq
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.sepcon_def intro: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_solver_entail_wit_1_2 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_entail_wit_1_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have eq: "x2 - x1 = AbsDiff x1 x2"
      using pre(1) by (simp add: P029_817A_treasure_hunt_lib.AbsDiff_def)
    show ?thesis using pre eq
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.sepcon_def intro: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have eq: "y1 - y2 = AbsDiff y1 y2"
      by (rule proof_of_solver_entail_wit_2_1_split_goal_1[rule_format, OF pre])
    show ?thesis using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have eq: "y2 - y1 = AbsDiff y1 y2"
      by (rule proof_of_solver_entail_wit_2_2_split_goal_1[rule_format, OF pre])
    show ?thesis using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have result: "Spec x1 y1 x2 y2 x y 0"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format]; fact)
    show ?thesis using result
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have result: "Spec x1 y1 x2 y2 x y 1"
      by (rule proof_of_solver_return_wit_2_split_goal_1[rule_format]; fact)
    show ?thesis using result
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_3 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have result: "Spec x1 y1 x2 y2 x y 0"
      by (rule proof_of_solver_return_wit_3_split_goal_1[rule_format]; fact)
    show ?thesis using result
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_4 [P029_817A_treasure_hunt_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises pre for x1 y1 x2 y2 x y
  proof -
    have result: "Spec x1 y1 x2 y2 x y 0"
      by (rule proof_of_solver_return_wit_4_split_goal_1[rule_format]; fact)
    show ?thesis using result
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
