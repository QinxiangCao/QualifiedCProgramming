theory Always_pos_proof_manual
  imports Always_pos_goal Always_pos_proof_auto

  Always_pos_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: Always_pos_goal.Always_pos_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_Always_positive_simple_return_wit_1_split_goal_1: "vc.Always_positive_simple_return_wit_1_split_goal_1"
  unfolding Always_pos_def
  by (auto split: if_splits)

lemma proof_of_Always_positive_simple_return_wit_2_split_goal_1: "vc.Always_positive_simple_return_wit_2_split_goal_1"
  proof (intro allI impI)
  fix a b c :: int
  assume apos: "0 < a" and cut: "zquot (b*b) 4 < a*c"
  assume "a \<noteq> 0" "-2147483648 < a" "a \<le> 2147483647"
    "-2147483648 < b" "b \<le> 2147483647" "-2147483648 < c" "c \<le> 2147483647"
  have sq: "0 \<le> b*b" by simp
  have bound: "b*b < 4*(a*c)" using quotient_cut__arith[OF sq, of "a*c"] cut by blast
  have discr: "\<not> 0 \<le> b*b - 4*a*c" using bound by (simp add: algebra_simps)
  show "1 = Always_pos a b c" unfolding Always_pos_def using apos discr by simp
qed

lemma proof_of_Always_positive_simple_return_wit_3_split_goal_1: "vc.Always_positive_simple_return_wit_3_split_goal_1"
  proof (intro allI impI)
  fix a b c :: int
  assume cut: "a*c \<le> zquot (b*b) 4"
  assume "a \<noteq> 0" "-2147483648 < a" "a \<le> 2147483647"
    "-2147483648 < b" "b \<le> 2147483647" "-2147483648 < c" "c \<le> 2147483647"
  have sq: "0 \<le> b*b" by simp
  have bound: "4*(a*c) \<le> b*b" using quotient_cut__arith[OF sq, of "a*c"] cut by linarith
  show "0 = Always_pos a b c" unfolding Always_pos_def using bound by (simp add: algebra_simps)
qed

lemma proof_of_Always_positive_simple_return_wit_4_split_goal_1: "vc.Always_positive_simple_return_wit_4_split_goal_1"
  unfolding Always_pos_def by simp

lemma proof_of_Always_positive_entail_wit_2_split_goal_1: "vc.Always_positive_entail_wit_2_split_goal_1"
  by (auto simp: algebra_simps)

lemma proof_of_Always_positive_return_wit_1_split_goal_1: "vc.Always_positive_return_wit_1_split_goal_1"
  by (auto simp: Always_pos_def)

lemma proof_of_Always_positive_return_wit_2_split_goal_1: "vc.Always_positive_return_wit_2_split_goal_1"
  proof (intro allI impI)
  fix a b c d delta0 delta2 delta1 :: int
  assume ap: "a > 0" and dn: "d \<noteq> 0" and exit: "delta2 > delta1"
    and dp: "0 < d" and db: "d \<le> 4"
    and d0: "delta0 = b * b" and d2: "delta2 = a * c"
    and inv: "delta0 = delta1 + (4 - d) * delta2"
    and p: "0 < a * c" and an: "a \<noteq> 0"
    and al: "-2147483648 < a" and au: "a \<le> 2147483647"
    and bl: "-2147483648 < b" and bu: "b \<le> 2147483647"
    and cl: "-2147483648 < c" and cu: "c \<le> 2147483647"
  have nonneg: "0 \<le> (d - 1) * (a * c)"
  proof (rule mult_nonneg_nonneg)
    show "0 \<le> d - 1" using dp by linarith
    show "0 \<le> a * c" using p by linarith
  qed
  have inv': "b * b = delta1 + (4 - d) * (a * c)"
    using inv by (simp only: d0 d2)
  have below: "delta1 < a * c" using exit by (simp only: d2)
  have balance: "b * b - 4 * a * c = delta1 - a * c - (d - 1) * (a * c)"
    unfolding inv' by (simp add: algebra_simps)
  have disc: "b * b - 4 * a * c < 0"
    using below balance nonneg by linarith
  show "1 = Always_pos a b c"
    using ap disc by (simp add: Always_pos_def)
qed

lemma proof_of_Always_positive_return_wit_3_split_goal_1: "vc.Always_positive_return_wit_3_split_goal_1"
  proof (intro allI impI)
  fix a b c :: int
  assume ac: "a * c \<le> 0"
  have square: "0 \<le> b * b" by (rule zero_le_square)
  have disc: "0 \<le> b * b - 4 * a * c"
    using ac square by (simp only: mult.assoc; linarith)
  show "0 = Always_pos a b c"
    by (simp only: Always_pos_def disc if_True if_cancel)
qed

lemma proof_of_Always_positive_return_wit_4_split_goal_1: "vc.Always_positive_return_wit_4_split_goal_1"
  proof (intro allI impI)
  fix a b c d delta0 delta2 delta1 :: int
  assume exit: "delta1 - delta2 \<ge> 0" and final_d: "d - 1 = 0"
    and order: "delta2 \<le> delta1" and dp: "0 < d" and db: "d \<le> 4"
    and d0: "delta0 = b * b" and d2: "delta2 = a * c"
    and inv: "delta0 = delta1 + (4 - d) * delta2"
    and p: "0 < a * c" and an: "a \<noteq> 0"
    and al: "-2147483648 < a" and au: "a \<le> 2147483647"
    and bl: "-2147483648 < b" and bu: "b \<le> 2147483647"
    and cl: "-2147483648 < c" and cu: "c \<le> 2147483647"
  have d: "d = 1" using final_d by linarith
  have inv': "b * b = delta1 + 3 * (a * c)"
    using inv by (simp add: d0 d2 d)
  have above: "a * c \<le> delta1" using order by (simp only: d2)
  have balance: "b * b - 4 * a * c = delta1 - a * c"
    unfolding inv' by (simp add: algebra_simps)
  have disc: "0 \<le> b * b - 4 * a * c"
    using above balance by linarith
  show "0 = Always_pos a b c"
    using disc by (simp add: Always_pos_def)
qed

lemma proof_of_Always_positive_return_wit_5_split_goal_1: "vc.Always_positive_return_wit_5_split_goal_1"
  unfolding Always_pos_def by simp

lemma proof_of_Always_positive_simple_return_wit_1 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    note S = proof_of_Always_positive_simple_return_wit_1_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_simple_return_wit_2 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    note S = proof_of_Always_positive_simple_return_wit_2_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_simple_return_wit_3 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    note S = proof_of_Always_positive_simple_return_wit_3_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_simple_return_wit_4 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    note S = proof_of_Always_positive_simple_return_wit_4_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_entail_wit_2 [Always_pos_goal_vc_proofs]: "vc.Always_positive_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c d delta0 delta2 delta1
  proof -
    note S = proof_of_Always_positive_entail_wit_2_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c, THEN spec, of d, THEN spec, of delta0, THEN spec, of delta2, THEN spec, of delta1]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_return_wit_1 [Always_pos_goal_vc_proofs]: "vc.Always_positive_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c d delta0 delta2 delta1
  proof -
    note S = proof_of_Always_positive_return_wit_1_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c, THEN spec, of d, THEN spec, of delta0, THEN spec, of delta2, THEN spec, of delta1]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_return_wit_2 [Always_pos_goal_vc_proofs]: "vc.Always_positive_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c d delta0 delta2 delta1
  proof -
    note S = proof_of_Always_positive_return_wit_2_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c, THEN spec, of d, THEN spec, of delta0, THEN spec, of delta2, THEN spec, of delta1]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_return_wit_3 [Always_pos_goal_vc_proofs]: "vc.Always_positive_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    note S = proof_of_Always_positive_return_wit_3_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_return_wit_4 [Always_pos_goal_vc_proofs]: "vc.Always_positive_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c d delta0 delta2 delta1
  proof -
    note S = proof_of_Always_positive_return_wit_4_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c, THEN spec, of d, THEN spec, of delta0, THEN spec, of delta2, THEN spec, of delta1]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

lemma proof_of_Always_positive_return_wit_5 [Always_pos_goal_vc_proofs]: "vc.Always_positive_return_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    note S = proof_of_Always_positive_return_wit_5_split_goal_1[THEN spec, of a, THEN spec, of b, THEN spec, of c]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      using S H by blast
  qed
  done

end

end
