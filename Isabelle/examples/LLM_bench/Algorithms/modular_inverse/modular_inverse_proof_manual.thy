theory modular_inverse_proof_manual
  imports modular_inverse_goal modular_inverse_proof_auto

  modular_inverse_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: modular_inverse_goal.modular_inverse_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_modular_inverse_return_wit_1_split_goal_1: "vc.modular_inverse_return_wit_1_split_goal_1"
  by (intro allI impI; rule bezout_remainder__remainder_branches(2); simp_all)

lemma proof_of_modular_inverse_return_wit_1_split_goal_2: "vc.modular_inverse_return_wit_1_split_goal_2"
  by (intro allI impI; rule remainder_bounds__remainder_branches(1); linarith)

lemma proof_of_modular_inverse_return_wit_2_split_goal_1: "vc.modular_inverse_return_wit_2_split_goal_1"
  by (intro allI impI; rule bezout_remainder__remainder_branches(1); simp_all)

lemma proof_of_modular_inverse_return_wit_2_split_goal_2: "vc.modular_inverse_return_wit_2_split_goal_2"
  by (intro allI impI; rule remainder_bounds__remainder_branches(2); linarith)

lemma proof_of_modular_inverse_return_wit_1 [modular_inverse_goal_vc_proofs]: "vc.modular_inverse_return_wit_1"
  proof (rule disjI2, intro allI impI)
  fix a m retval x y :: int
  assume H: "zrem x m < 0" "retval = gcd a m"
    "a*x + m*y = gcd a m" "1 < m" "0 < a" "a < m" "gcd a m = 1"
  have P: "ModularInverse a m (zrem x m + m)"
    using proof_of_modular_inverse_return_wit_1_split_goal_1
      [THEN spec, of a, THEN spec, of m, THEN spec, of retval, THEN spec, of x,
       THEN spec, of y] H by blast
  have Q: "0 \<le> zrem x m + m"
    using proof_of_modular_inverse_return_wit_1_split_goal_2
      [THEN spec, of a, THEN spec, of m, THEN spec, of retval, THEN spec, of x,
       THEN spec, of y] H by blast
  show "(TT && emp) |--
    ((\<lceil>ModularInverse a m (zrem x m + m)\<rceil>\<^sub>p &&
      \<lceil>0 \<le> zrem x m + m\<rceil>\<^sub>p) && emp)"
    using P Q unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def by blast
qed

lemma proof_of_modular_inverse_return_wit_2 [modular_inverse_goal_vc_proofs]: "vc.modular_inverse_return_wit_2"
  proof (rule disjI2, intro allI impI)
  fix a m retval x y :: int
  assume H: "0 \<le> zrem x m" "retval = gcd a m"
    "a*x + m*y = gcd a m" "1 < m" "0 < a" "a < m" "gcd a m = 1"
  have P: "ModularInverse a m (zrem x m)"
    using proof_of_modular_inverse_return_wit_2_split_goal_1
      [THEN spec, of a, THEN spec, of m, THEN spec, of retval, THEN spec, of x,
       THEN spec, of y] H by blast
  have Q: "zrem x m < m"
    using proof_of_modular_inverse_return_wit_2_split_goal_2
      [THEN spec, of a, THEN spec, of m, THEN spec, of retval, THEN spec, of x,
       THEN spec, of y] H by blast
  show "(TT && emp) |--
    ((\<lceil>ModularInverse a m (zrem x m)\<rceil>\<^sub>p &&
      \<lceil>zrem x m < m\<rceil>\<^sub>p) && emp)"
    using P Q unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def by blast
qed

end

end
