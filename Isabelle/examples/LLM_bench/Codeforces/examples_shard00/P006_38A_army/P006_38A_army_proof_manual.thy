theory P006_38A_army_proof_manual
  imports P006_38A_army_goal P006_38A_army_proof_auto
  P006_38A_army_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P006_38A_army_goal.P006_38A_army_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_4_split_goal_1: "vc.solver_safety_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for years d a b i ans
  proof -
    have hr: "0 \<le> i - 1 \<and> i - 1 < Zlength years"
      using h(1,5,6,8) by linarith
    have hb: "1 \<le> Znth (i - 1) years 0 \<and> Znth (i - 1) years 0 \<le> 100"
      using h(4)[rule_format, OF hr] .
    have hn: "Znth i (0 # years) 0 = Znth (i - 1) years 0"
      using h(5,6) by (intro Znth_cons; linarith)
    have hi: "i - a \<le> 99" using h(1,3,5,8) by linarith
    have hm: "100 * (i - a) \<le> 100 * 99"
      by (rule mult_left_mono[OF hi]; simp)
    have hadd: "ans + Znth i (0 # years) 0 \<le> 100 * (i - a) + 100"
      using add_mono[OF h(10) hb[THEN conjunct2]] hn by simp
    have hsmall: "ans + Znth i (0 # years) 0 \<le> 10000"
      using order_trans[OF hadd add_right_mono[OF hm, of 100]] by simp
    have hu: "ans + Znth i (0 # years) 0 \<le> 2147483647"
      using hsmall by (rule order_trans; simp)
    show ?thesis
      using hu by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_safety_wit_4_split_goal_2: "vc.solver_safety_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for years d a b i ans
  proof -
    have hr: "0 \<le> i - 1 \<and> i - 1 < Zlength years"
      using h(1,5,6,8) by linarith
    have hb: "1 \<le> Znth (i - 1) years 0 \<and> Znth (i - 1) years 0 \<le> 100"
      using h(4)[rule_format, OF hr] .
    have hn: "Znth i (0 # years) 0 = Znth (i - 1) years 0"
      using h(5,6) by (intro Znth_cons; linarith)
    have hnonneg: "0 \<le> ans + Znth i (0 # years) 0"
      using h(9) hb hn by linarith
    have hl: "-2147483648 \<le> ans + Znth i (0 # years) 0"
      using hnonneg by (rule order_trans[rotated]; simp)
    show ?thesis
      using hl by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (simp add: P006_38A_army_lib.Spec_def sublist_def drop_all)

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for years a b i ans
  proof -
    have hi: "i \<le> Zlength years" using h(1,8) by linarith
    show ?thesis
      by (rule Spec_succ__loop_step[rule_format(no_asm), OF h(5) h(6) hi h(11)])
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for years a b i ans
  proof -
    have hr: "0 \<le> i - 1 \<and> i - 1 < Zlength years"
      using h(1,5,6,8) by linarith
    have hb: "1 \<le> Znth (i - 1) years 0 \<and> Znth (i - 1) years 0 \<le> 100"
      using h(4)[rule_format, OF hr] .
    have hn: "Znth i (0 # years) 0 = Znth (i - 1) years 0"
      using h(5,6) by (intro Znth_cons; linarith)
    have hadd: "ans + Znth i (0 # years) 0 \<le> 100 * (i - a) + 100"
      using add_mono[OF h(10) hb[THEN conjunct2]] hn by simp
    show ?thesis using hadd by (simp add: algebra_simps)
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_3: "vc.solver_entail_wit_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises h for years a b i ans
  proof -
    have hr: "0 \<le> i - 1 \<and> i - 1 < Zlength years"
      using h(1,5,6,8) by linarith
    have hb: "1 \<le> Znth (i - 1) years 0 \<and> Znth (i - 1) years 0 \<le> 100"
      using h(4)[rule_format, OF hr] .
    have hn: "Znth i (0 # years) 0 = Znth (i - 1) years 0"
      using h(5,6) by (intro Znth_cons; linarith)
    show ?thesis using h(9) hb hn by linarith
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises p for years a b i ans
  proof -
    have eq: "i = b" using p by linarith
    show ?thesis using p eq by simp
  qed
  done

lemma proof_of_solver_safety_wit_4 [P006_38A_army_goal_vc_proofs]: "vc.solver_safety_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for years d a b i ans
  proof -
    note hu = proof_of_solver_safety_wit_4_split_goal_1[rule_format(no_asm), OF h]
    note hl = proof_of_solver_safety_wit_4_split_goal_2[rule_format(no_asm), OF h]
    show ?thesis using hu hl
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def)
  qed
  done

lemma proof_of_solver_entail_wit_1 [P006_38A_army_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for years a b
  proof -
    note s1 = proof_of_solver_entail_wit_1_split_goal_1[THEN spec[where x=years], THEN spec[where x=a], THEN spec[where x=b]]
    note s2 = legacy_solver_entail_wit_1_split_goal_2__named_migration[
      THEN spec[where x=years], THEN spec[where x=a], THEN spec[where x=b]]
    have hs: "P006_38A_army_lib.Spec (Zlength years + 1) years a a 0"
      using s1 p by blast
    have hr: "\<forall>idx::int. 0 \<le> idx \<and> idx < Zlength years \<longrightarrow> 1 \<le> Znth idx years 0 \<and> Znth idx years 0 \<le> 100"
      using s2 p by blast
    show ?thesis
      using hs hr by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_2 [P006_38A_army_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for years a b i ans
  proof -
    note hs = proof_of_solver_entail_wit_2_split_goal_1[rule_format(no_asm), OF h]
    note hu = proof_of_solver_entail_wit_2_split_goal_2[rule_format(no_asm), OF h]
    note hl = proof_of_solver_entail_wit_2_split_goal_3[rule_format(no_asm), OF h]
    show ?thesis using hs hu hl
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P006_38A_army_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for years a b i ans
  proof -
    note S = proof_of_solver_return_wit_1_split_goal_1[THEN spec[where x=years], THEN spec[where x=a], THEN spec[where x=b], THEN spec[where x=i], THEN spec[where x=ans]]
    have result: "Spec (Zlength years + 1) years a b ans"
      using S p by blast
    show ?thesis using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

end

end
