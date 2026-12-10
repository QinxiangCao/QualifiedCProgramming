theory P027_1800D_remove_two_letters_proof_manual
  imports P027_1800D_remove_two_letters_goal P027_1800D_remove_two_letters_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P027_1800D_remove_two_letters_goal.P027_1800D_remove_two_letters_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal for xs0 n0
    using EqualGapTwoCount_bounds__gap_count_transitions[where s=xs0 and upto=0] by linarith
  done

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  apply (intro allI impI)
  subgoal for xs0 n0
    using EqualGapTwoCount_bounds__gap_count_transitions[where s=xs0 and upto=0] by linarith
  done

lemma proof_of_solver_entail_wit_1_split_goal_3: "vc.solver_entail_wit_1_split_goal_3"
  apply (intro allI impI)
  subgoal for xs0 n0
    using EqualGapTwoCount_bounds__gap_count_transitions[where s=xs0 and upto=0] by linarith
  done

lemma legacy_solver_entail_wit_1_split_goal_4__retired:
  "(\<forall> (text::(int list)) (n_pre::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n_pre = (Zlength text)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122))))))"
  by blast

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  by (intro allI impI; linarith)

lemma proof_of_solver_entail_wit_2_1_split_goal_2: "vc.solver_entail_wit_2_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have B0: "0 \<le> i0 \<and> i0 < Zlength xs0" using h by linarith
    have B2: "0 \<le> i0+2 \<and> i0+2 < Zlength xs0" using h by linarith
    have E: "Znth i0 xs0 0 = Znth (i0+2) xs0 0"
      using h(1) unfolding Znth_app_left__gap_count_transitions[OF B0]
        Znth_app_left__gap_count_transitions[OF B2] .
    have S: "EqualGapTwoCount xs0 (i0+1) = EqualGapTwoCount xs0 i0 + 1"
      by (rule EqualGapTwoCount_step_eq__gap_count_transitions[OF h(7) E])
    show ?thesis using h(11) S by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_1_split_goal_3: "vc.solver_entail_wit_2_1_split_goal_3"
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have N: "0 \<le> i0+1" using h(7) by linarith
    show ?thesis using EqualGapTwoCount_bounds__gap_count_transitions[OF N, where s=xs0] by blast
  qed
  done

lemma proof_of_solver_entail_wit_2_1_split_goal_4: "vc.solver_entail_wit_2_1_split_goal_4"
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have N: "0 \<le> i0+1" using h(7) by linarith
    show ?thesis using EqualGapTwoCount_bounds__gap_count_transitions[OF N, where s=xs0] by blast
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have B0: "0 \<le> i0 \<and> i0 < Zlength xs0" using h by linarith
    have B2: "0 \<le> i0+2 \<and> i0+2 < Zlength xs0" using h by linarith
    have E: "Znth i0 xs0 0 \<noteq> Znth (i0+2) xs0 0"
      using h(1) unfolding Znth_app_left__gap_count_transitions[OF B0]
        Znth_app_left__gap_count_transitions[OF B2] .
    have S: "EqualGapTwoCount xs0 (i0+1) = EqualGapTwoCount xs0 i0"
      by (rule EqualGapTwoCount_step_neq__gap_count_transitions[OF h(7) E])
    show ?thesis using h(11) S by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_2: "vc.solver_entail_wit_2_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have N: "0 \<le> i0+1" using h(7) by linarith
    show ?thesis using EqualGapTwoCount_bounds__gap_count_transitions[OF N, where s=xs0] by blast
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_3: "vc.solver_entail_wit_2_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have N: "0 \<le> i0+1" using h(7) by linarith
    show ?thesis using EqualGapTwoCount_bounds__gap_count_transitions[OF N, where s=xs0] by blast
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n0 idx0 ans0
  proof -
    have h_end: "idx0 = Zlength xs0 - 2" using h(1,5,7) by linarith
    have h_lower: "list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) xs0"
    proof (rule Forall_Znth_intro__final_cardinality[where d=0])
      fix k assume hk: "0 \<le> k \<and> k < Zlength xs0"
      show "97 \<le> Znth k xs0 0 \<and> Znth k xs0 0 \<le> 122"
        using h(4)[THEN spec[where x=k]] hk by (rule mp)
    qed
    have h_spec: "Spec xs0 ((Zlength xs0-1) - EqualGapTwoCount xs0 (Zlength xs0-2))"
      by (rule remove_two_spec_count__final_cardinality[OF h(2) h_lower])
    show ?thesis using h_spec h(5,10) h_end by simp
  qed
  done

lemma proof_of_solver_entail_wit_1 [P027_1800D_remove_two_letters_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n0
  proof -
    have S1: "n0-1 = n0-1-EqualGapTwoCount xs0 0"
      using proof_of_solver_entail_wit_1_split_goal_1[THEN spec, of xs0, THEN spec, of n0] h by blast
    have S2: "EqualGapTwoCount xs0 0 \<le> 0"
      using proof_of_solver_entail_wit_1_split_goal_2[THEN spec, of xs0, THEN spec, of n0] h by blast
    have S3: "0 \<le> EqualGapTwoCount xs0 0"
      using proof_of_solver_entail_wit_1_split_goal_3[THEN spec, of xs0, THEN spec, of n0] h by blast
    show ?thesis using S1 S2 S3
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq; blast)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P027_1800D_remove_two_letters_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have S1: "1 \<le> a0-1"
      using proof_of_solver_entail_wit_2_1_split_goal_1[THEN spec, of xs0, THEN spec, of n0, THEN spec, of i0, THEN spec, of a0] h by blast
    have S2: "a0-1 = n0-1-EqualGapTwoCount xs0 (i0+1)"
      using proof_of_solver_entail_wit_2_1_split_goal_2[THEN spec, of xs0, THEN spec, of n0, THEN spec, of i0, THEN spec, of a0] h by blast
    have S3: "EqualGapTwoCount xs0 (i0+1) \<le> i0+1"
      using proof_of_solver_entail_wit_2_1_split_goal_3[THEN spec, of xs0, THEN spec, of n0, THEN spec, of i0, THEN spec, of a0] h by blast
    have S4: "0 \<le> EqualGapTwoCount xs0 (i0+1)"
      using proof_of_solver_entail_wit_2_1_split_goal_4[THEN spec, of xs0, THEN spec, of n0, THEN spec, of i0, THEN spec, of a0] h by blast
    show ?thesis using S1 S2 S3 S4
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq; blast)
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P027_1800D_remove_two_letters_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n0 i0 a0
  proof -
    have S1: "a0 = n0-1-EqualGapTwoCount xs0 (i0+1)"
      using proof_of_solver_entail_wit_2_2_split_goal_1[THEN spec, of xs0, THEN spec, of n0, THEN spec, of i0, THEN spec, of a0] h by blast
    have S2: "EqualGapTwoCount xs0 (i0+1) \<le> i0+1"
      using proof_of_solver_entail_wit_2_2_split_goal_2[THEN spec, of xs0, THEN spec, of n0, THEN spec, of i0, THEN spec, of a0] h by blast
    have S3: "0 \<le> EqualGapTwoCount xs0 (i0+1)"
      using proof_of_solver_entail_wit_2_2_split_goal_3[THEN spec, of xs0, THEN spec, of n0, THEN spec, of i0, THEN spec, of a0] h by blast
    show ?thesis using S1 S2 S3
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq; blast)
  qed
  done

lemma proof_of_solver_return_wit_1 [P027_1800D_remove_two_letters_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n0 idx0 ans0
  proof -
    note h0 = spec[OF proof_of_solver_return_wit_1_split_goal_1, of xs0]
    note h1 = spec[OF h0, of n0]
    note h2 = spec[OF h1, of idx0]
    note h3 = spec[OF h2, of ans0]
    have h_spec: "Spec xs0 ans0" using h3 h by blast
    show ?thesis
      using h_spec by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
