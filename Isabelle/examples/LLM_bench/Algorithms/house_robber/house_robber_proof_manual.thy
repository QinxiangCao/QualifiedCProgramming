theory house_robber_proof_manual
  imports house_robber_goal house_robber_proof_auto

  house_robber_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: house_robber_goal.house_robber_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_rob_safety_wit_4_split_goal_1: "vc.rob_safety_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l nums n i prev1 prev2
  proof -
    have B: "0 \<le> prev2 + Znth i l 0 \<and> prev2 + Znth i l 0 \<le> 1000000000"
      by (rule take_range__bounds[OF H(3) H(2) H(4) H(5) H(6) H(1) H(8)])
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_rob_safety_wit_4_split_goal_2: "vc.rob_safety_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l nums n i prev1 prev2
  proof -
    have B: "0 \<le> prev2 + Znth i l 0 \<and> prev2 + Znth i l 0 \<le> 1000000000"
      by (rule take_range__bounds[OF H(3) H(2) H(4) H(5) H(6) H(1) H(8)])
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_rob_entail_wit_1_split_goal_1: "vc.rob_entail_wit_1_split_goal_1"
  unfolding HouseRobberDPState_def
  using RobPrefixOpt_zero by simp

lemma proof_of_rob_entail_wit_2_1_split_goal_1: "vc.rob_entail_wit_2_1_split_goal_1"
  by (intro allI impI; rule house_robber_lib.house_robber_dp_step_take; assumption)

lemma proof_of_rob_entail_wit_2_2_split_goal_1: "vc.rob_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n i prev1 prev2
  proof -
    have bound: "i + 1 \<le> Zlength l" using H(2,4) by linarith
    show ?thesis
      by (rule house_robber_lib.HouseRobberDPState_skip_step[OF H(9) H(1) bound])
  qed
  done

lemma proof_of_rob_return_wit_1_split_goal_1: "vc.rob_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n i p1 p2
  proof -
    have E: "i = Zlength l" using H(1,3,7) by linarith
    show ?thesis using H(8)
      unfolding HouseRobberDPState_def RobPrefixOpt_def HouseRobberAnswer_def
      by (simp only: E; elim conjE; assumption)
  qed
  done

lemma proof_of_rob_safety_wit_4 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l nums n i prev1 prev2
  proof -
    note A0 = proof_of_rob_safety_wit_4_split_goal_1
    note A1 = spec[OF A0, where x=l]
    note A2 = spec[OF A1, where x=nums]
    note A3 = spec[OF A2, where x=n]
    note A4 = spec[OF A3, where x=i]
    note A5 = spec[OF A4, where x=prev1]
    note A6 = spec[OF A5, where x=prev2]
    note A7 = mp[OF A6 H(1)]
    note A8 = mp[OF A7 H(2)]
    note A9 = mp[OF A8 H(3)]
    note A10 = mp[OF A9 H(4)]
    note A11 = mp[OF A10 H(5)]
    note A12 = mp[OF A11 H(6)]
    note A13 = mp[OF A12 H(7)]
    note A = mp[OF A13 H(8)]
    note B0 = proof_of_rob_safety_wit_4_split_goal_2
    note B1 = spec[OF B0, where x=l]
    note B2 = spec[OF B1, where x=nums]
    note B3 = spec[OF B2, where x=n]
    note B4 = spec[OF B3, where x=i]
    note B5 = spec[OF B4, where x=prev1]
    note B6 = spec[OF B5, where x=prev2]
    note B7 = mp[OF B6 H(1)]
    note B8 = mp[OF B7 H(2)]
    note B9 = mp[OF B8 H(3)]
    note B10 = mp[OF B9 H(4)]
    note B11 = mp[OF B10 H(5)]
    note B12 = mp[OF B11 H(6)]
    note B13 = mp[OF B12 H(7)]
    note B = mp[OF B13 H(8)]
    show ?thesis using A B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_rob_entail_wit_1 [house_robber_goal_vc_proofs]: "vc.rob_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    note S = proof_of_rob_entail_wit_1_split_goal_1
    note S1 = spec[OF S, where x=l]
    note S2 = spec[OF S1, where x=n]
    have P: "HouseRobberDPState l 0 0 0" using S2 H by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using P by auto
  qed
  done

lemma proof_of_rob_entail_wit_2_1 [house_robber_goal_vc_proofs]: "vc.rob_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i prev1 prev2
  proof -
    note S = proof_of_rob_entail_wit_2_1_split_goal_1
    note S1 = spec[OF S, where x=l]
    note S2 = spec[OF S1, where x=n]
    note S3 = spec[OF S2, where x=i]
    note S4 = spec[OF S3, where x=prev1]
    note S5 = spec[OF S4, where x=prev2]
    note P = S5[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4),
      THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9)]
    show ?thesis
      using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_rob_entail_wit_2_2 [house_robber_goal_vc_proofs]: "vc.rob_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i prev1 prev2
  proof -
    note S = proof_of_rob_entail_wit_2_2_split_goal_1
    note S1 = spec[OF S, where x=l]
    note S2 = spec[OF S1, where x=n]
    note S3 = spec[OF S2, where x=i]
    note S4 = spec[OF S3, where x=prev1]
    note S5 = spec[OF S4, where x=prev2]
    note P = S5[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4),
      THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9)]
    show ?thesis
      using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_rob_return_wit_1 [house_robber_goal_vc_proofs]: "vc.rob_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i p1 p2
  proof -
    note S = proof_of_rob_return_wit_1_split_goal_1
    note S1 = spec[OF S, where x=l]
    note S2 = spec[OF S1, where x=n]
    note S3 = spec[OF S2, where x=i]
    note S4 = spec[OF S3, where x=p1]
    note S5 = spec[OF S4, where x=p2]
    note P = S5[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
      THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
      THEN mp, OF H(7), THEN mp, OF H(8)]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using P by auto
  qed
  done

end

end

