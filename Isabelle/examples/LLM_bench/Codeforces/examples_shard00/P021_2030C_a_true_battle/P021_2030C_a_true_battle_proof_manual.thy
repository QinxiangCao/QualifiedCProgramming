theory P021_2030C_a_true_battle_proof_manual
  imports P021_2030C_a_true_battle_goal P021_2030C_a_true_battle_proof_auto

  P021_2030C_a_true_battle_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P021_2030C_a_true_battle_goal.P021_2030C_a_true_battle_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (auto simp: NoAdjacentOnesBefore_def)

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have B: "0 \<le> n - 1" "n - 1 < Zlength xs" using H by linarith+
    have N: "nat (n - 1) < length xs" using B by simp
    have E: "Znth (n - 1) (xs @ [0]) 0 = Znth (n - 1) xs 0"
      using N by (simp add: Znth_def nth_append)
    show ?thesis using H(1) E by simp
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_3: "vc.solver_entail_wit_1_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have B: "0 < Zlength xs" using H by linarith
    have E: "Znth 0 (xs @ [0]) 0 = Znth 0 xs 0"
      using B by (simp add: Znth_def nth_append)
    show ?thesis using H(2) E by simp
  qed
  done

lemma legacy_solver_entail_wit_1_split_goal_4__retired:
  "(\<forall> (values::(int list)) (n_pre::int).
      (((Znth (n_pre - 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n_pre = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49))))))"
  by (simp)

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n i
  proof -
    have B: "0 \<le> i" "i < Zlength xs" using H by linarith+
    have N: "nat i < length xs" using B by simp
    have E: "Znth i (xs @ [0]) 0 = Znth i xs 0"
      using N by (simp add: Znth_def nth_append)
    have D: "Znth i xs 0 \<noteq> 49 \<or> Znth (i + 1) xs 0 \<noteq> 49"
      using H(1) E by simp
    show ?thesis by (rule no_adjacent_ones_before_succ__loop_transition[OF H(9) H(11) D])
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n i
  proof -
    have B: "0 \<le> i + 1" "i + 1 < Zlength xs" using H by linarith+
    have N: "nat (i + 1) < length xs" using B by simp
    have E: "Znth (i + 1) (xs @ [0]) 0 = Znth (i + 1) xs 0"
      using N by (simp add: Znth_def nth_append)
    have D: "Znth i xs 0 \<noteq> 49 \<or> Znth (i + 1) xs 0 \<noteq> 49"
      using H(1) E by simp
    show ?thesis by (rule no_adjacent_ones_before_succ__loop_transition[OF H(10) H(12) D])
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  by (intro allI impI; rule spec_zero_from_completed_scan__final_results; assumption)

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n i
  proof -
    have B: "i < Zlength xs" "0 \<le> i + 1" "i + 1 < Zlength xs"
      using H(3,4,10) by linarith+
    have A: "Znth i xs 0 = 49" "Znth (i + 1) xs 0 = 49"
      using H(1,2) Znth_append_left__all[OF H(10) B(1)]
        Znth_append_left__all[OF B(2,3)] by simp_all
    have "HasAdjacentOnes xs"
      unfolding HasAdjacentOnes_def using H(10) B(3) A by blast
    then show ?thesis unfolding Spec_def WinningCriterion_def by simp
  qed
  done

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have B: "(0::int) < Zlength xs" using H(3) by linarith
    have "Znth 0 xs 0 = 49"
      using H(1) Znth_append_left__all[OF order_refl B] by simp
    then show ?thesis unfolding Spec_def WinningCriterion_def by simp
  qed
  done

lemma proof_of_solver_return_wit_4_split_goal_1: "vc.solver_return_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have B: "0 \<le> n - 1" "n - 1 < Zlength xs" using H(3,4) by linarith+
    have "Znth (Zlength xs - 1) xs 0 = 49"
      using H(1,3) Znth_append_left__all[OF B] by simp
    then show ?thesis unfolding Spec_def WinningCriterion_def by simp
  qed
  done

lemma proof_of_solver_entail_wit_1 [P021_2030C_a_true_battle_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have A: "NoAdjacentOnesBefore xs 0"
      using proof_of_solver_entail_wit_1_split_goal_1[THEN spec[where x=xs], THEN spec[where x=n]] H by blast
    have B: "Znth (n - 1) xs 0 \<noteq> 49"
      using proof_of_solver_entail_wit_1_split_goal_2[THEN spec[where x=xs], THEN spec[where x=n]] H by blast
    have C: "Znth 0 xs 0 \<noteq> 49"
      using proof_of_solver_entail_wit_1_split_goal_3[THEN spec[where x=xs], THEN spec[where x=n]] H by blast
    show ?thesis using A B C
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P021_2030C_a_true_battle_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n i
  proof -
    have A: "NoAdjacentOnesBefore xs (i + 1)"
      using proof_of_solver_entail_wit_2_1_split_goal_1[THEN spec[where x=xs], THEN spec[where x=n], THEN spec[where x=i]] H by blast
    show ?thesis using A
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P021_2030C_a_true_battle_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n i
  proof -
    have A: "NoAdjacentOnesBefore xs (i + 1)"
      using proof_of_solver_entail_wit_2_2_split_goal_1[THEN spec[where x=xs], THEN spec[where x=n], THEN spec[where x=i]] H by blast
    show ?thesis using A
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P021_2030C_a_true_battle_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n i
  proof -
    have S: "Spec xs 0"
      using proof_of_solver_return_wit_1_split_goal_1[THEN spec[where x=xs], THEN spec[where x=n], THEN spec[where x=i]] H
      by blast
    show ?thesis using S by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P021_2030C_a_true_battle_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n i
  proof -
    have S: "Spec xs 1"
      using proof_of_solver_return_wit_2_split_goal_1[THEN spec[where x=xs], THEN spec[where x=n], THEN spec[where x=i]] H
      by blast
    show ?thesis using S by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_return_wit_3 [P021_2030C_a_true_battle_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have S: "Spec xs 1"
      using proof_of_solver_return_wit_3_split_goal_1[THEN spec[where x=xs], THEN spec[where x=n]] H
      by blast
    show ?thesis using S by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_return_wit_4 [P021_2030C_a_true_battle_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have S: "Spec xs 1"
      using proof_of_solver_return_wit_4_split_goal_1[THEN spec[where x=xs], THEN spec[where x=n]] H
      by blast
    show ?thesis using S by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

end

end
