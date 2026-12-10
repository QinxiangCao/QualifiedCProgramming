theory P002_1747A_two_groups_proof_manual
  imports P002_1747A_two_groups_goal P002_1747A_two_groups_proof_auto

  P002_1747A_two_groups_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P002_1747A_two_groups_goal.P002_1747A_two_groups_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_llabs_return_wit_1_split_goal_1: "vc.llabs_return_wit_1_split_goal_1"
  by (intro allI impI; simp add: abs_of_neg)

lemma proof_of_llabs_return_wit_2_split_goal_1: "vc.llabs_return_wit_2_split_goal_1"
  by (intro allI impI; simp add: abs_of_nonneg)

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def ListLib.sum_def)

(* The current split no longer repeats this range fact; preserve the old complete proof. *)
lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (input::(int list)) (n_pre::int).
      ((n_pre = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> (((-1000000000) <= (Znth i input 0)) & ((Znth i input 0) <= 1000000000)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000))))))"
  by (intro allI impI; simp_all)

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n i s
  proof -
    have R: "0 \<le> i \<and> i < n" using H(1,6) by simp
    note B = H(5)[THEN spec, of i, THEN mp, OF R]
    show ?thesis using B H(9) by (simp add: algebra_simps; linarith)
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for xs n i s
  proof -
    have I: "i < Zlength xs" using H(1,4) by simp
    note E = prefix_step__prefix_sum[OF H(6) I]
    show ?thesis using H(8) E by simp
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for input n i sum retval
  proof -
    have IL: "i = Zlength input" using H(2,5,8) by linarith
    have F: "Positional.sublist 0 i input = input"
      by (rule sublist_self[OF IL])
    show "P002_1747A_two_groups_lib.Spec input retval"
      using P002_1747A_two_groups_lib.spec_abs_total__final_result[of input]
      by (simp only: H(1) H(9) F)
  qed
  done

lemma proof_of_llabs_return_wit_1 [P002_1747A_two_groups_goal_vc_proofs]: "vc.llabs_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x
  proof -
    note T = proof_of_llabs_return_wit_1_split_goal_1[THEN spec, of x]
    note P = mp[OF mp[OF mp[OF T H(1)] H(2)] H(3)]
    show ?thesis using P
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def; blast)
  qed
  done

lemma proof_of_llabs_return_wit_2 [P002_1747A_two_groups_goal_vc_proofs]: "vc.llabs_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x
  proof -
    note T = proof_of_llabs_return_wit_2_split_goal_1[THEN spec, of x]
    note P = mp[OF mp[OF mp[OF T H(1)] H(2)] H(3)]
    show ?thesis using P
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def; blast)
  qed
  done

lemma proof_of_solver_entail_wit_1 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    note S1 = proof_of_solver_entail_wit_1_split_goal_1[THEN spec, THEN spec, THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4)]
    show ?thesis
      apply (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def mem_Collect_eq)
      using S1 by blast
  qed
  done

lemma proof_of_solver_entail_wit_2 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n i s
  proof -
    note S1 = proof_of_solver_entail_wit_2_split_goal_1[THEN spec, THEN spec, THEN spec, THEN spec, THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10)]
    note S2 = proof_of_solver_entail_wit_2_split_goal_2[THEN spec, THEN spec, THEN spec, THEN spec, THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10)]
    show ?thesis
      apply (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def mem_Collect_eq)
      using S1 S2 by blast
  qed
  done

lemma proof_of_solver_return_wit_1 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n i sum retval
  proof -
    note T = proof_of_solver_return_wit_1_split_goal_1
      [THEN spec, of input, THEN spec, of n, THEN spec, of i,
       THEN spec, of sum, THEN spec, of retval]
    note T1 = mp[OF T H(1)]
    note T2 = mp[OF T1 H(2)]
    note T3 = mp[OF T2 H(3)]
    note T4 = mp[OF T3 H(4)]
    note T5 = mp[OF T4 H(5)]
    note T6 = mp[OF T5 H(6)]
    note T7 = mp[OF T6 H(7)]
    note T8 = mp[OF T7 H(8)]
    note T9 = mp[OF T8 H(9)]
    note T10 = mp[OF T9 H(10)]
    note P = mp[OF T10 H(11)]
    show ?thesis using P
      by (simp only: DerivedNamesSig.derivable1_def
          DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def; blast)
  qed
  done

end

end
