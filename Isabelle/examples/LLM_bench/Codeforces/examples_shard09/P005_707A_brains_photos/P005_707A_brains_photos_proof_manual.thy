theory P005_707A_brains_photos_proof_manual
  imports P005_707A_brains_photos_goal P005_707A_brains_photos_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P005_707A_brains_photos_goal.P005_707A_brains_photos_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for photo n m d
    by (rule pre_rectangular_facts__initialization[OF H(5) H(6)])
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_3: "vc.solver_entail_wit_1_split_goal_3"
  by auto
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_4: "vc.solver_entail_wit_1_split_goal_4"
  by auto
*)

lemma proof_of_solver_entail_wit_1 [P005_707A_brains_photos_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3
  proof -
    note S0 = proof_of_solver_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)]]
    note S1 = proof_of_solver_entail_wit_1_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P005_707A_brains_photos_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for photo n m i d
  proof -
    have no_color: "\<not> HasColor photo"
    proof
      assume "HasColor photo"
      then obtain c where C: "c \<in> set (concat photo)" "c = 67 \<or> c = 77 \<or> c = 89"
        using has_color_concat_characterization__results by (blast 6)
      obtain k where K: "0 \<le> k \<and> k < Zlength (concat photo)" "Znth k (concat photo) 0 = c"
        using In_Znth_Zlength__results[OF C(1), where d=0] by (blast 6)
      have h_ki: "k < i" using K(1) P(1,9,11) by linarith
      have h_scan: "((Znth k (concat photo) 0 \<noteq> 67) \<and> (Znth k (concat photo) 0 \<noteq> 77)) \<and> (Znth k (concat photo) 0 \<noteq> 89)"
        using P(12)[THEN spec, where x=k] K(1) h_ki by (blast 6)
      show False using h_scan K(2) C(2) by (blast 6)
    qed
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using no_color unfolding Spec_def SolverReturnBridge_def
      by (auto simp only: mem_Collect_eq HOL.simp_thms intro!: exI[of _ False])
  qed
  done

lemma proof_of_solver_return_wit_2 [P005_707A_brains_photos_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for photo n m i d
  proof -
    have bound: "0 \<le> i \<and> i < Zlength (concat photo)" using P(3,11,12) by linarith
    have member: "Znth i (concat photo) 0 \<in> set (concat photo)"
      by (rule Znth_In_range__results[OF bound])
    have color: "HasColor photo"
      using member P(1) has_color_concat_characterization__results by (blast 6)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using color unfolding Spec_def SolverReturnBridge_def
      by (auto simp only: mem_Collect_eq HOL.simp_thms intro!: exI[of _ True])
  qed
  done

lemma proof_of_solver_return_wit_3 [P005_707A_brains_photos_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for photo n m i d
  proof -
    have bound: "0 \<le> i \<and> i < Zlength (concat photo)" using P(2,10,11) by linarith
    have member: "Znth i (concat photo) 0 \<in> set (concat photo)"
      by (rule Znth_In_range__results[OF bound])
    have color: "HasColor photo"
      using member P(1) has_color_concat_characterization__results by (blast 6)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using color unfolding Spec_def SolverReturnBridge_def
      by (auto simp only: mem_Collect_eq HOL.simp_thms intro!: exI[of _ True])
  qed
  done

lemma proof_of_solver_return_wit_4 [P005_707A_brains_photos_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for photo n m i d
  proof -
    have bound: "0 \<le> i \<and> i < Zlength (concat photo)" using P(4,12,13) by linarith
    have member: "Znth i (concat photo) 0 \<in> set (concat photo)"
      by (rule Znth_In_range__results[OF bound])
    have color: "HasColor photo"
      using member P(1) has_color_concat_characterization__results by (blast 6)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using color unfolding Spec_def SolverReturnBridge_def
      by (auto simp only: mem_Collect_eq HOL.simp_thms intro!: exI[of _ True])
  qed
  done

end

end

