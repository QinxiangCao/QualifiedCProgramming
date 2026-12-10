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

lemma legacy_solver_entail_wit_1_split_goal_3__retired:
  "(\<forall> (photo::((int list) list)) (n_pre::int) (m_pre::int) default__List_Z.
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 100) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 100) \<longrightarrow>
      (n_pre = (Zlength photo)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((Zlength (Znth i photo default__List_Z)) = m_pre))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m_pre)) \<longrightarrow> (((((((Znth j (Znth i_2 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      (\<forall> r_2::int. (((0 <= r_2) & (r_2 < n_pre)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m_pre)) \<longrightarrow> (((((((Znth c (Znth r_2 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_2 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_2 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_2 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_2 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_2 photo default__List_Z) 0) = 66))))))))"
  by auto

lemma legacy_solver_entail_wit_1_split_goal_4__retired:
  "(\<forall> (photo::((int list) list)) (n_pre::int) (m_pre::int) default__List_Z.
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 100) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 100) \<longrightarrow>
      (n_pre = (Zlength photo)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((Zlength (Znth i photo default__List_Z)) = m_pre))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m_pre)) \<longrightarrow> (((((((Znth j (Znth i_2 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_2 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n_pre)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m_pre)))))"
  by auto

lemma proof_of_solver_entail_wit_1 [P005_707A_brains_photos_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for photo n m d
  proof -
    note S1 = proof_of_solver_entail_wit_1_split_goal_1[THEN spec[where x=photo], THEN spec[where x=n], THEN spec[where x=m], THEN spec[where x=d]]
    note S2 = proof_of_solver_entail_wit_1_split_goal_2[THEN spec[where x=photo], THEN spec[where x=n], THEN spec[where x=m], THEN spec[where x=d]]
    note s1 = S1[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7)]
    note s2 = S2[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7)]
    show ?thesis using s1 s2
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq; blast)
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
        using has_color_concat_characterization__results by blast
      obtain k where K: "0 \<le> k \<and> k < Zlength (concat photo)" "Znth k (concat photo) 0 = c"
        using In_Znth_Zlength__results[OF C(1), where d=0] by blast
      have h_ki: "k < i" using K(1) P(1,9,11) by linarith
      have h_scan: "((Znth k (concat photo) 0 \<noteq> 67) \<and> (Znth k (concat photo) 0 \<noteq> 77)) \<and> (Znth k (concat photo) 0 \<noteq> 89)"
        using P(12)[THEN spec, where x=k] K(1) h_ki by blast
      show False using h_scan K(2) C(2) by blast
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
      using member P(1) has_color_concat_characterization__results by blast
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
      using member P(1) has_color_concat_characterization__results by blast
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
      using member P(1) has_color_concat_characterization__results by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using color unfolding Spec_def SolverReturnBridge_def
      by (auto simp only: mem_Collect_eq HOL.simp_thms intro!: exI[of _ True])
  qed
  done

end

end
