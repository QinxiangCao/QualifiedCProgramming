theory test_prime_proof_manual
  imports test_prime_goal test_prime_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: test_prime_goal.test_prime_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_test_prime_entail_wit_1_split_goal_1: "vc.test_prime_entail_wit_1_split_goal_1"
  by (intro allI impI; rule test_prime_lib.no_factor_between_empty; simp)

lemma proof_of_test_prime_entail_wit_2_split_goal_1: "vc.test_prime_entail_wit_2_split_goal_1"
  by (intro allI impI; rule test_prime_lib.no_factor_between_snoc; assumption)

lemma proof_of_test_prime_return_wit_1_split_goal_1: "vc.test_prime_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix x d :: int
  assume h: "x \<le> d" "2 \<le> d" "d \<le> x" "2 \<le> x"
    "x \<le> 1000000000" "\<not> test_prime_lib.HasFactorBetween x 2 d"
  have "d = x" using h(1,3) by linarith
  with h(4,6) show "prime x" by (auto intro: test_prime_lib.prime_of_no_factor_from_2)
qed

lemma proof_of_test_prime_return_wit_2_split_goal_1: "vc.test_prime_return_wit_2_split_goal_1"
  by (intro allI impI; rule test_prime_lib.not_prime_of_mod_factor; assumption)

lemma proof_of_test_prime_return_wit_3_split_goal_1: "vc.test_prime_return_wit_3_split_goal_1"
  by (intro allI impI; rule test_prime_lib.not_prime_lt_2; assumption)

lemma proof_of_test_prime_sqrt_entail_wit_1_split_goal_1: "vc.test_prime_sqrt_entail_wit_1_split_goal_1"
  by (intro allI impI; rule test_prime_lib.no_factor_between_empty; simp)

lemma proof_of_test_prime_sqrt_entail_wit_2_split_goal_1: "vc.test_prime_sqrt_entail_wit_2_split_goal_1"
  by (intro allI impI; rule test_prime_lib.no_factor_between_snoc; assumption)

lemma proof_of_test_prime_sqrt_return_wit_1_split_goal_1: "vc.test_prime_sqrt_return_wit_1_split_goal_1"
  by (intro allI impI; rule test_prime_lib.prime_of_no_factor_before_square; assumption)

lemma proof_of_test_prime_sqrt_return_wit_2_split_goal_1: "vc.test_prime_sqrt_return_wit_2_split_goal_1"
  proof (intro allI impI)
  fix x d :: int
  assume rem: "Coqlib.zrem x d = 0" and square: "d * d \<le> x"
    and d: "2 \<le> d" and "d \<le> 31624" and "2 \<le> x"
    and "x \<le> 1000000000" and "\<not> test_prime_lib.HasFactorBetween x 2 d"
  have "d * 1 < d * d" using d by (intro mult_strict_left_mono) auto
  then have dx: "d < x" using square by linarith
  show "\<not> prime x" by (rule test_prime_lib.not_prime_of_mod_factor[OF d dx rem])
qed

lemma proof_of_test_prime_sqrt_return_wit_3_split_goal_1: "vc.test_prime_sqrt_return_wit_3_split_goal_1"
  by (intro allI impI; rule test_prime_lib.not_prime_lt_2; assumption)

lemma proof_of_test_prime_entail_wit_1 [test_prime_goal_vc_proofs]: "vc.test_prime_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have p: "\<not> HasFactorBetween x 2 2"
      using proof_of_test_prime_entail_wit_1_split_goal_1[THEN spec[where x=x]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_entail_wit_2 [test_prime_goal_vc_proofs]: "vc.test_prime_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x d
  proof -
    have p: "\<not> HasFactorBetween x 2 (d + 1)"
      using proof_of_test_prime_entail_wit_2_split_goal_1[THEN spec[where x=x], THEN spec[where x=d]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_return_wit_1 [test_prime_goal_vc_proofs]: "vc.test_prime_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x d
  proof -
    have p: "prime x"
      using proof_of_test_prime_return_wit_1_split_goal_1[THEN spec[where x=x], THEN spec[where x=d]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_return_wit_2 [test_prime_goal_vc_proofs]: "vc.test_prime_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x d
  proof -
    have p: "\<not> prime x"
      using proof_of_test_prime_return_wit_2_split_goal_1[THEN spec[where x=x], THEN spec[where x=d]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_return_wit_3 [test_prime_goal_vc_proofs]: "vc.test_prime_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have p: "\<not> prime x"
      using proof_of_test_prime_return_wit_3_split_goal_1[THEN spec[where x=x]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_sqrt_entail_wit_1 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have p: "\<not> HasFactorBetween x 2 2"
      using proof_of_test_prime_sqrt_entail_wit_1_split_goal_1[THEN spec[where x=x]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_sqrt_entail_wit_2 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x d
  proof -
    have p: "\<not> HasFactorBetween x 2 (d + 1)"
      using proof_of_test_prime_sqrt_entail_wit_2_split_goal_1[THEN spec[where x=x], THEN spec[where x=d]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_sqrt_return_wit_1 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x d
  proof -
    have p: "prime x"
      using proof_of_test_prime_sqrt_return_wit_1_split_goal_1[THEN spec[where x=x], THEN spec[where x=d]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_sqrt_return_wit_2 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x d
  proof -
    have p: "\<not> prime x"
      using proof_of_test_prime_sqrt_return_wit_2_split_goal_1[THEN spec[where x=x], THEN spec[where x=d]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_test_prime_sqrt_return_wit_3 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have p: "\<not> prime x"
      using proof_of_test_prime_sqrt_return_wit_3_split_goal_1[THEN spec[where x=x]] h by blast
    show ?thesis using p unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

end

end
