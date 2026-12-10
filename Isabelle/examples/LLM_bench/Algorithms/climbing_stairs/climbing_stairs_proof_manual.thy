theory climbing_stairs_proof_manual
  imports climbing_stairs_goal climbing_stairs_proof_auto

  climbing_stairs_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: climbing_stairs_goal.climbing_stairs_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_climbStairs_safety_wit_4_split_goal_1: "vc.climbStairs_safety_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n i pre cur
  proof -
    have C: "climbing_stairs_lib.ClimbingStairsCount i (pre + cur)"
      by (rule next_count__loop_transition[OF H(4) H(8) H(9)])
    have N: "0 \<le> i" using H(4) by linarith
    have U: "i \<le> 45" using H(1,3) by linarith
    have B: "pre + cur \<le> 2147483647"
      by (rule climbing_stairs_lib.ClimbingStairsCount_int_range_upto_45__loop_transition[OF N U C])
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_climbStairs_safety_wit_4_split_goal_2: "vc.climbStairs_safety_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for n i pre cur
  proof -
    have B: "-2147483648 \<le> pre + cur" using H(6,7) by linarith
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_climbStairs_entail_wit_1_split_goal_1: "vc.climbStairs_entail_wit_1_split_goal_1"
  by (simp add: climbing_stairs_lib.ClimbingStairsCount_one)

lemma proof_of_climbStairs_entail_wit_1_split_goal_2: "vc.climbStairs_entail_wit_1_split_goal_2"
  by (simp add: climbing_stairs_lib.ClimbingStairsCount_zero)

lemma proof_of_climbStairs_entail_wit_2_split_goal_1: "vc.climbStairs_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n i pre cur
    using next_count__loop_transition[OF H(4) H(8) H(9)] by simp
  done

lemma proof_of_climbStairs_entail_wit_2_split_goal_2: "vc.climbStairs_entail_wit_2_split_goal_2"
  by simp

lemma proof_of_climbStairs_return_wit_1_split_goal_1: "vc.climbStairs_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for n i prev curr
  proof -
    have hi: "i - 1 = n" using h(1) h(5) by linarith
    show ?thesis using h(9) by (simp only: hi)
  qed
  done

lemma proof_of_climbStairs_safety_wit_4 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_safety_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n i pre cur
  proof -
    note A1 = spec[OF proof_of_climbStairs_safety_wit_4_split_goal_1, where x=n]
    note A2 = spec[OF A1, where x=i]
    note A3 = spec[OF A2, where x=pre]
    note A4 = spec[OF A3, where x=cur]
    note A5 = A4[THEN mp, OF H(1)]
    note A6 = A5[THEN mp, OF H(2)]
    note A7 = A6[THEN mp, OF H(3)]
    note A8 = A7[THEN mp, OF H(4)]
    note A9 = A8[THEN mp, OF H(5)]
    note A10 = A9[THEN mp, OF H(6)]
    note A11 = A10[THEN mp, OF H(7)]
    note A12 = A11[THEN mp, OF H(8)]
    note A = A12[THEN mp, OF H(9)]
    note B1 = spec[OF proof_of_climbStairs_safety_wit_4_split_goal_2, where x=n]
    note B2 = spec[OF B1, where x=i]
    note B3 = spec[OF B2, where x=pre]
    note B4 = spec[OF B3, where x=cur]
    note B5 = B4[THEN mp, OF H(1)]
    note B6 = B5[THEN mp, OF H(2)]
    note B7 = B6[THEN mp, OF H(3)]
    note B8 = B7[THEN mp, OF H(4)]
    note B9 = B8[THEN mp, OF H(5)]
    note B10 = B9[THEN mp, OF H(6)]
    note B11 = B10[THEN mp, OF H(7)]
    note B12 = B11[THEN mp, OF H(8)]
    note B = B12[THEN mp, OF H(9)]
    show ?thesis using A B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_climbStairs_entail_wit_1 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n_pre
proof -
  have lo: "1 \<le> n_pre" using H(1) .
  have hi: "n_pre \<le> 45" using H(2) .
  have C1: "climbing_stairs_lib.ClimbingStairsCount ((2::int) - 1) 1"
  proof -
    note S = proof_of_climbStairs_entail_wit_1_split_goal_1
    note Sn = spec[OF S, where x=n_pre]
    show ?thesis by (rule mp[OF mp[OF Sn lo] hi])
  qed
  have C0: "climbing_stairs_lib.ClimbingStairsCount ((2::int) - 2) 1"
  proof -
    note S = proof_of_climbStairs_entail_wit_1_split_goal_2
    note Sn = spec[OF S, where x=n_pre]
    show ?thesis by (rule mp[OF mp[OF Sn lo] hi])
  qed
  show ?thesis
    using C1 C0
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def
    by auto
qed
  done

lemma proof_of_climbStairs_entail_wit_2 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n i pre cur
  proof -
    note A1 = spec[OF proof_of_climbStairs_entail_wit_2_split_goal_1, where x=n]
    note A2 = spec[OF A1, where x=i]
    note A3 = spec[OF A2, where x=pre]
    note A4 = spec[OF A3, where x=cur]
    note A5 = A4[THEN mp, OF H(1)]
    note A6 = A5[THEN mp, OF H(2)]
    note A7 = A6[THEN mp, OF H(3)]
    note A8 = A7[THEN mp, OF H(4)]
    note A9 = A8[THEN mp, OF H(5)]
    note A10 = A9[THEN mp, OF H(6)]
    note A11 = A10[THEN mp, OF H(7)]
    note A12 = A11[THEN mp, OF H(8)]
    note A = A12[THEN mp, OF H(9)]
    note B1 = spec[OF proof_of_climbStairs_entail_wit_2_split_goal_2, where x=n]
    note B2 = spec[OF B1, where x=i]
    note B3 = spec[OF B2, where x=pre]
    note B4 = spec[OF B3, where x=cur]
    note B5 = B4[THEN mp, OF H(1)]
    note B6 = B5[THEN mp, OF H(2)]
    note B7 = B6[THEN mp, OF H(3)]
    note B8 = B7[THEN mp, OF H(4)]
    note B9 = B8[THEN mp, OF H(5)]
    note B10 = B9[THEN mp, OF H(6)]
    note B11 = B10[THEN mp, OF H(7)]
    note B12 = B11[THEN mp, OF H(8)]
    note B = B12[THEN mp, OF H(9)]
    show ?thesis using A B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_climbStairs_return_wit_1 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n i prev curr
  proof -
    have hc: "ClimbingStairsCount n curr"
      using proof_of_climbStairs_return_wit_1_split_goal_1
        [rule_format, OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9)] .
    show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def hc)
  qed
  done

end

end
