theory gcd_proof_manual
  imports gcd_goal gcd_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: gcd_goal.gcd_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_gcd_return_wit_1_split_goal_1: "vc.gcd_return_wit_1_split_goal_1"
  proof -
  show ?thesis
    apply (intro allI impI)
    subgoal premises H for x y retval
    proof -
      have G: "gcd y (zrem x y) = gcd x y"
      proof -
        have "gcd y (zrem x y) = gcd y (zquot x y * y + zrem x y)"
          by (rule gcd_add_mult[symmetric])
        also have "... = gcd y x" by (simp only: zquot_rem_recompose)
        also have "... = gcd x y" by (rule gcd.commute)
        finally show ?thesis .
      qed
      show ?thesis using H(1) G by simp
    qed
    done
qed

lemma proof_of_gcd_return_wit_2_split_goal_1: "vc.gcd_return_wit_2_split_goal_1"
  by simp

lemma proof_of_gcd_partial_solve_wit_2_pure_split_goal_1: "vc.gcd_partial_solve_wit_2_pure_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for x y
  proof -
    have Ylo: "-2147483647 \<le> y" using H(7) by linarith
    have Yhi: "y \<le> 2147483647" using H(4) by simp
    have AY: "abs y \<le> 2147483647"
      using Ylo Yhi by (simp add: abs_le_iff)
    have R: "- abs y + 1 \<le> zrem x y"
      using Signed_Division.smod_int_range[where a=x and b=y, OF H(2)]
      unfolding zrem_def by simp
    have B: "INT_MIN < zrem x y" using R AY by linarith
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_gcd_return_wit_1 [gcd_goal_vc_proofs]: "vc.gcd_return_wit_1"
  proof -
  note S = proof_of_gcd_return_wit_1_split_goal_1
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for x y retval
    proof -
      have P: "retval = gcd x y" by (rule S[rule_format (no_asm), OF H])
      show ?thesis using P
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        by simp
    qed
    done
qed

lemma proof_of_gcd_return_wit_2 [gcd_goal_vc_proofs]: "vc.gcd_return_wit_2"
  proof -
  note S = proof_of_gcd_return_wit_2_split_goal_1
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for x y retval
    proof -
      have P: "retval = Zgcd x 0" by (rule S[rule_format (no_asm), OF H])
      show ?thesis using P
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        by simp
    qed
    done
qed

lemma proof_of_gcd_partial_solve_wit_2_pure [gcd_goal_vc_proofs]: "vc.gcd_partial_solve_wit_2_pure"
  by (rule disjI2, rule proof_of_gcd_partial_solve_wit_2_pure_split_goal_1)

end

end
