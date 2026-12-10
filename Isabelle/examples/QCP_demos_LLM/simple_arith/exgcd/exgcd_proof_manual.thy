theory exgcd_proof_manual
  imports exgcd_goal exgcd_proof_auto

  exgcd_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: exgcd_goal.exgcd_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_exgcd_safety_wit_15_split_goal_1: "vc.exgcd_safety_wit_15_split_goal_1"
  apply (intro allI impI)
  subgoal for a b xp yp retval X Y
    using quotient_bound_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_exgcd_safety_wit_15_split_goal_2: "vc.exgcd_safety_wit_15_split_goal_2"
  apply (intro allI impI)
  subgoal for a b xp yp retval X Y
    using quotient_bound_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_exgcd_safety_wit_16_split_goal_1: "vc.exgcd_safety_wit_16_split_goal_1"
  apply (intro allI impI)
  subgoal for a b xp yp retval X Y
    using quotient_bound_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_exgcd_safety_wit_16_split_goal_2: "vc.exgcd_safety_wit_16_split_goal_2"
  apply (intro allI impI)
  subgoal for a b xp yp retval X Y
    using quotient_bound_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_exgcd_safety_wit_18_split_goal_1: "vc.exgcd_safety_wit_18_split_goal_1"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    intro: machine_bounds_general__exgcd_all(1))

lemma proof_of_exgcd_safety_wit_18_split_goal_2: "vc.exgcd_safety_wit_18_split_goal_2"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    intro: machine_bounds_general__exgcd_all(2))

lemma proof_of_exgcd_safety_wit_19_split_goal_1: "vc.exgcd_safety_wit_19_split_goal_1"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    intro: machine_bounds_general__exgcd_all(3))

lemma proof_of_exgcd_safety_wit_19_split_goal_2: "vc.exgcd_safety_wit_19_split_goal_2"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    intro: machine_bounds_general__exgcd_all(4))

lemma proof_of_exgcd_return_wit_1_split_goal_1: "vc.exgcd_return_wit_1_split_goal_1"
  by (auto)

lemma proof_of_exgcd_return_wit_1_split_goal_2: "vc.exgcd_return_wit_1_split_goal_2"
  by (auto simp: gcd_zrem_base__exgcd_all)

lemma proof_of_exgcd_return_wit_1_split_goal_3: "vc.exgcd_return_wit_1_split_goal_3"
  by (simp add: gcd_zrem_base__exgcd_all)

lemma proof_of_exgcd_return_wit_2_split_goal_1: "vc.exgcd_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal for a b retval X Y
    using terminal_bounds_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: gcd_rem_terminal__exgcd_all)
  done

lemma proof_of_exgcd_return_wit_2_split_goal_2: "vc.exgcd_return_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal for a b retval X Y
    using terminal_bounds_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: gcd_rem_terminal__exgcd_all)
  done

lemma proof_of_exgcd_return_wit_2_split_goal_3: "vc.exgcd_return_wit_2_split_goal_3"
  apply (intro allI impI)
  subgoal for a b retval X Y
    using terminal_bounds_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: gcd_rem_terminal__exgcd_all)
  done

lemma proof_of_exgcd_return_wit_2_split_goal_4: "vc.exgcd_return_wit_2_split_goal_4"
  apply (intro allI impI)
  subgoal for a b retval X Y
    using terminal_bounds_terminal__exgcd_all[where a=a and b=b and Y=Y]
    by (auto simp: gcd_rem_terminal__exgcd_all)
  done

lemma proof_of_exgcd_return_wit_3_split_goal_1: "vc.exgcd_return_wit_3_split_goal_1"
  by (auto intro: recursive_bounds_general__exgcd_all(1))

lemma proof_of_exgcd_return_wit_3_split_goal_2: "vc.exgcd_return_wit_3_split_goal_2"
  by (simp add: gcd_rem_general__exgcd_all)

lemma proof_of_exgcd_return_wit_3_split_goal_3: "vc.exgcd_return_wit_3_split_goal_3"
  by (auto intro: bezout_step_general__exgcd_all)

lemma proof_of_exgcd_return_wit_3_split_goal_4: "vc.exgcd_return_wit_3_split_goal_4"
  by (simp add: gcd_rem_general__exgcd_all)

lemma proof_of_exgcd_return_wit_4_split_goal_1: "vc.exgcd_return_wit_4_split_goal_1"
  by (auto)

lemma proof_of_exgcd_return_wit_4_split_goal_2: "vc.exgcd_return_wit_4_split_goal_2"
  by (auto simp: abs_if)

lemma proof_of_exgcd_return_wit_4_split_goal_3: "vc.exgcd_return_wit_4_split_goal_3"
  by (auto)

lemma proof_of_exgcd_return_wit_5_split_goal_1: "vc.exgcd_return_wit_5_split_goal_1"
  by (auto)

lemma proof_of_exgcd_return_wit_5_split_goal_2: "vc.exgcd_return_wit_5_split_goal_2"
  by (auto)

lemma proof_of_exgcd_return_wit_5_split_goal_3: "vc.exgcd_return_wit_5_split_goal_3"
  by (auto)

lemma proof_of_exgcd_return_wit_6_split_goal_1: "vc.exgcd_return_wit_6_split_goal_1"
  by (auto)

lemma proof_of_exgcd_return_wit_6_split_goal_2: "vc.exgcd_return_wit_6_split_goal_2"
  by (auto simp: abs_if)

lemma proof_of_exgcd_return_wit_6_split_goal_3: "vc.exgcd_return_wit_6_split_goal_3"
  by (auto)

lemma proof_of_exgcd_partial_solve_wit_4_pure_split_goal_1: "vc.exgcd_partial_solve_wit_4_pure_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp; metis rem_bounds_precondition__exgcd_all(1))

lemma proof_of_exgcd_partial_solve_wit_4_pure_split_goal_2: "vc.exgcd_partial_solve_wit_4_pure_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp; metis rem_bounds_precondition__exgcd_all(2))

lemma proof_of_exgcd_safety_wit_15 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_15"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b xp yp ret X Y
  proof -
    note S1 = proof_of_exgcd_safety_wit_15_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S2 = proof_of_exgcd_safety_wit_15_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    from S1[rule_format, OF H] S2[rule_format, OF H] show ?thesis
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_exgcd_safety_wit_16 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_16"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b xp yp ret X Y
  proof -
    note S1 = proof_of_exgcd_safety_wit_16_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S2 = proof_of_exgcd_safety_wit_16_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    from S1[rule_format, OF H] S2[rule_format, OF H] show ?thesis
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_exgcd_safety_wit_18 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_18"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b xp yp ret X Y
  proof -
    note S1 = proof_of_exgcd_safety_wit_18_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S2 = proof_of_exgcd_safety_wit_18_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    from S1[rule_format, OF H] S2[rule_format, OF H] show ?thesis
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_exgcd_safety_wit_19 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_19"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b xp yp ret X Y
  proof -
    note S1 = proof_of_exgcd_safety_wit_19_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S2 = proof_of_exgcd_safety_wit_19_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of xp, THEN spec, of yp, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    from S1[rule_format, OF H] S2[rule_format, OF H] show ?thesis
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_exgcd_return_wit_1 [exgcd_goal_vc_proofs]: "vc.exgcd_return_wit_1"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b ret X Y
  proof -
    note S1 = proof_of_exgcd_return_wit_1_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S2 = proof_of_exgcd_return_wit_1_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S3 = proof_of_exgcd_return_wit_1_split_goal_3[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    from S1[rule_format, OF H] S2[rule_format, OF H] S3[rule_format, OF H] show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_exgcd_return_wit_2 [exgcd_goal_vc_proofs]: "vc.exgcd_return_wit_2"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b ret X Y
  proof -
    note S1 = proof_of_exgcd_return_wit_2_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S2 = proof_of_exgcd_return_wit_2_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S3 = proof_of_exgcd_return_wit_2_split_goal_3[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S4 = proof_of_exgcd_return_wit_2_split_goal_4[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    from S1[rule_format, OF H] S2[rule_format, OF H] S3[rule_format, OF H] S4[rule_format, OF H] show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_exgcd_return_wit_3 [exgcd_goal_vc_proofs]: "vc.exgcd_return_wit_3"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b ret X Y
  proof -
    note S1 = proof_of_exgcd_return_wit_3_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S2 = proof_of_exgcd_return_wit_3_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S3 = proof_of_exgcd_return_wit_3_split_goal_3[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    note S4 = proof_of_exgcd_return_wit_3_split_goal_4[THEN spec, of a, THEN spec, of b, THEN spec, of ret, THEN spec, of X, THEN spec, of Y]
    from S1[rule_format, OF H] S2[rule_format, OF H] S3[rule_format, OF H] S4[rule_format, OF H] show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_exgcd_return_wit_4 [exgcd_goal_vc_proofs]: "vc.exgcd_return_wit_4"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b ret
  proof -
    note S1 = proof_of_exgcd_return_wit_4_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    note S2 = proof_of_exgcd_return_wit_4_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    note S3 = proof_of_exgcd_return_wit_4_split_goal_3[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    from S1[rule_format, OF H] S2[rule_format, OF H] S3[rule_format, OF H] show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_exgcd_return_wit_5 [exgcd_goal_vc_proofs]: "vc.exgcd_return_wit_5"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b ret
  proof -
    note S1 = proof_of_exgcd_return_wit_5_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    note S2 = proof_of_exgcd_return_wit_5_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    note S3 = proof_of_exgcd_return_wit_5_split_goal_3[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    from S1[rule_format, OF H] S2[rule_format, OF H] S3[rule_format, OF H] show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_exgcd_return_wit_6 [exgcd_goal_vc_proofs]: "vc.exgcd_return_wit_6"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b ret
  proof -
    note S1 = proof_of_exgcd_return_wit_6_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    note S2 = proof_of_exgcd_return_wit_6_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    note S3 = proof_of_exgcd_return_wit_6_split_goal_3[THEN spec, of a, THEN spec, of b, THEN spec, of ret]
    from S1[rule_format, OF H] S2[rule_format, OF H] S3[rule_format, OF H] show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_exgcd_partial_solve_wit_4_pure [exgcd_goal_vc_proofs]: "vc.exgcd_partial_solve_wit_4_pure"
  apply (rule disjI2, intro allI impI)
  subgoal premises H for a b x y
  proof -
    note S1 = proof_of_exgcd_partial_solve_wit_4_pure_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of x, THEN spec, of y]
    note S2 = proof_of_exgcd_partial_solve_wit_4_pure_split_goal_2[THEN spec, of a, THEN spec, of b, THEN spec, of x, THEN spec, of y]
    from S1[rule_format, OF H] S2[rule_format, OF H] show ?thesis
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_exgcd_Proof_entail_Inter [exgcd_goal_vc_proofs]: "vc.exgcd_Proof_entail_Inter"
  apply (intro allI)
  apply (rule frame_all_weakening__exgcd_all)
   apply unfold_locales
  unfolding DerivedNamesSig.orp_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by blast

end

end
