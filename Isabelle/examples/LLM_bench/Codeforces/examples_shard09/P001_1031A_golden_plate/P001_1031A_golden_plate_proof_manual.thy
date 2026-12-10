theory P001_1031A_golden_plate_proof_manual
  imports P001_1031A_golden_plate_goal P001_1031A_golden_plate_proof_auto

  P001_1031A_golden_plate_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P001_1031A_golden_plate_goal.P001_1031A_golden_plate_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (intro allI impI; presburger)

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for w hh k i total
  proof -
    have j: "0 \<le> i + 1" "i + 1 \<le> 25" using h by linarith+
    have wh: "w + hh - 2 \<le> (198::int)" using h by linarith
    have a: "2 * (i+1) * (w+hh-2) \<le> 2 * (i+1) * 198"
      using mult_left_mono[OF wh, of "2*(i+1)"] j by simp
    have b: "2 * (i+1) * (198::int) \<le> 9900" using j
      by (simp add: algebra_simps; linarith)
    have c: "0 \<le> 8 * (i+1) * i" using h j by (intro mult_nonneg_nonneg; linarith)
    have eq: "2*i*(w+hh-2)-8*i*(i-1)+(2*((w-4*i)+(hh-4*i))-4) =
      2*(i+1)*(w+hh-2)-8*(i+1)*i" by (simp add: algebra_simps)
    show ?thesis using a b c unfolding eq by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for w hh k i total
  proof -
    have j: "0 \<le> i+1" using h by linarith
    have wh: "0 \<le> w+hh+2-4*(i+1)" using h by presburger
    have prod: "0 \<le> 2*(i+1)*(w+hh+2-4*(i+1))"
      using j wh by (intro mult_nonneg_nonneg; linarith)
    have eq: "2*i*(w+hh-2)-8*i*(i-1)+(2*((w-4*i)+(hh-4*i))-4) =
      2*(i+1)*(w+hh+2-4*(i+1))" by (simp add: algebra_simps)
    show ?thesis unfolding eq using prod .
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_3: "vc.solver_entail_wit_2_split_goal_3"
  by (intro allI impI; simp add: algebra_simps)

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for w h k i total
  proof -
    have ik: "i=k" using H by linarith
    have w: "3\<le>w" and h: "3\<le>h" and k: "0\<le>k" and b: "4*k\<le>min w h+1"
      using H by linarith+
    show ?thesis using golden_plate_spec__ring_count[OF w h k b]
      by (simp add: ik)
  qed
  done

lemma proof_of_solver_entail_wit_1 [P001_1031A_golden_plate_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for w hh k
  proof -
    note bound = proof_of_solver_entail_wit_1_split_goal_1[rule_format, OF h]
    show ?thesis using bound
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2 [P001_1031A_golden_plate_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for w hh k i total
  proof -
    note upper = proof_of_solver_entail_wit_2_split_goal_1[rule_format, OF h]
    note lower = proof_of_solver_entail_wit_2_split_goal_2[rule_format, OF h]
    note eq = proof_of_solver_entail_wit_2_split_goal_3[rule_format, OF h]
    show ?thesis using upper lower eq
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P001_1031A_golden_plate_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for w h k i total
  proof -
    have S: "Spec w h k (2*i*(w+h-2)-8*i*(i-1))"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format, OF H])
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
