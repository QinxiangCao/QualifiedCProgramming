theory sieve_of_eratosthenes_proof_manual
  imports sieve_of_eratosthenes_goal sieve_of_eratosthenes_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sieve_of_eratosthenes_goal.sieve_of_eratosthenes_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solve_entail_wit_1_split_goal_1: "vc.solve_entail_wit_1_split_goal_1"
  by (intro allI impI; rule sieve_of_eratosthenes_lib.SieveInitPrefix_start__sieve_invariants; assumption)

lemma proof_of_solve_entail_wit_2_split_goal_1: "vc.solve_entail_wit_2_split_goal_1"
  by (intro allI impI; rule sieve_of_eratosthenes_lib.SieveInitPrefix_step__sieve_invariants; assumption)

lemma proof_of_solve_entail_wit_3_split_goal_1: "vc.solve_entail_wit_3_split_goal_1"
  by (intro allI impI; rule sieve_of_eratosthenes_lib.SieveInitPrefix_finish__sieve_invariants; assumption)

lemma proof_of_solve_entail_wit_4_split_goal_1: "vc.solve_entail_wit_4_split_goal_1"
  by (intro allI impI; rule SieveStage_mark_start__sieve_invariants; assumption)

lemma proof_of_solve_entail_wit_5_split_goal_1: "vc.solve_entail_wit_5_split_goal_1"
  by (intro allI impI; rule SieveMarkState_step__sieve_invariants; assumption)

lemma proof_of_solve_entail_wit_6_1_split_goal_1: "vc.solve_entail_wit_6_1_split_goal_1"
  by (intro allI impI; rule SieveMarkState_finish__sieve_invariants; assumption)

lemma proof_of_solve_entail_wit_6_2_split_goal_1: "vc.solve_entail_wit_6_2_split_goal_1"
  by (intro allI impI; rule SieveStage_skip_composite__sieve_invariants; assumption)

lemma proof_of_solve_return_wit_1_split_goal_1: "vc.solve_return_wit_1_split_goal_1"
  by (intro allI impI; rule SieveStage_implies_PrimeIndicatorList; assumption)

lemma proof_of_solve_entail_wit_1 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for initial n_pre
  proof -
    note S = proof_of_solve_entail_wit_1_split_goal_1[THEN spec[where x=initial], THEN spec[where x=n_pre]]
    note S1 = S[THEN mp, OF H(1)]
    note S2 = S1[THEN mp, OF H(2)]
    note S3 = S2[THEN mp, OF H(3)]
    have P: "sieve_of_eratosthenes_lib.SieveInitPrefix n_pre 1 initial" by (rule S3)
    show ?thesis
      using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_solve_entail_wit_2 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n_pre current_2 i
  proof -
    note S = proof_of_solve_entail_wit_2_split_goal_1[THEN spec[where x=n_pre], THEN spec[where x=current_2], THEN spec[where x=i]]
    note S1 = S[THEN mp, OF H(1)]
    note S2 = S1[THEN mp, OF H(2)]
    note S3 = S2[THEN mp, OF H(3)]
    note S4 = S3[THEN mp, OF H(4)]
    note S5 = S4[THEN mp, OF H(5)]
    note S6 = S5[THEN mp, OF H(6)]
    have P: "sieve_of_eratosthenes_lib.SieveInitPrefix n_pre (i + 1) (replace_Znth (i - 1) 1 current_2)" by (rule S6)
    show ?thesis
      using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_solve_entail_wit_3 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n_pre current_2 i
  proof -
    note S = proof_of_solve_entail_wit_3_split_goal_1[THEN spec[where x=n_pre], THEN spec[where x=current_2], THEN spec[where x=i]]
    note S1 = S[THEN mp, OF H(1)]
    note S2 = S1[THEN mp, OF H(2)]
    note S3 = S2[THEN mp, OF H(3)]
    note S4 = S3[THEN mp, OF H(4)]
    note S5 = S4[THEN mp, OF H(5)]
    note S6 = S5[THEN mp, OF H(6)]
    have P: "sieve_of_eratosthenes_lib.SieveStage n_pre 2 (replace_Znth (2 - 1) 1 (replace_Znth (1 - 1) 0 current_2))" by (rule S6)
    show ?thesis
      using P unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_solve_entail_wit_4 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n current i
  proof -
    note S = proof_of_solve_entail_wit_4_split_goal_1
    note T = S[THEN spec, where x=n, THEN spec, where x=current, THEN spec, where x=i]
    have M: "SieveMarkState n i (i * 2) current"
      by (rule T[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
          THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7)])
    show ?thesis using M
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solve_entail_wit_5 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n current i j
  proof -
    note S = proof_of_solve_entail_wit_5_split_goal_1
    note T = S[THEN spec, where x=n, THEN spec, where x=current, THEN spec, where x=i, THEN spec, where x=j]
    have M: "SieveMarkState n i (j + i) (replace_Znth (j - 1) 0 current)"
      by (rule T[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
          THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
          THEN mp, OF H(7), THEN mp, OF H(8)])
    show ?thesis using M
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solve_entail_wit_6_1 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_entail_wit_6_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for n current i j
  proof -
    have R: "SieveStage n (i + 1) current"
      by (rule proof_of_solve_entail_wit_6_1_split_goal_1[rule_format, OF p])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using R by simp
  qed
  done

lemma proof_of_solve_entail_wit_6_2 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_entail_wit_6_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for n current i
  proof -
    have R: "SieveStage n (i + 1) current"
      by (rule proof_of_solve_entail_wit_6_2_split_goal_1[rule_format, OF p])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using R by simp
  qed
  done

lemma proof_of_solve_return_wit_1 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for n current i
  proof -
    have R: "PrimeIndicatorList n current"
      by (rule proof_of_solve_return_wit_1_split_goal_1[rule_format, OF p])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using R by simp
  qed
  done

end

end

