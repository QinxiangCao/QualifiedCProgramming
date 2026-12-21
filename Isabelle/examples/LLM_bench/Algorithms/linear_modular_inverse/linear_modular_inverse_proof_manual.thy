theory linear_modular_inverse_proof_manual
  imports linear_modular_inverse_goal linear_modular_inverse_proof_auto

  linear_modular_inverse_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: linear_modular_inverse_goal.linear_modular_inverse_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma selected_size_int:
  "sizeof_for_arch CArch.Arch32.ptr_size SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance FET_int = 4"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_linear_modular_inverse_entail_wit_2_split_goal_1: "vc.linear_modular_inverse_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises P for p_pre vs i
  proof -
    have ib: "2 \<le> i \<and> i < p_pre" using P by linarith
    note B = prefix_bounds__recurrence[OF P(2) ib P(8)]
    show ?thesis using B by blast
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_2_split_goal_2: "vc.linear_modular_inverse_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises P for p_pre vs i
  proof -
    have ib: "2 \<le> i \<and> i < p_pre" using P by linarith
    note B = prefix_bounds__recurrence[OF P(2) ib P(8)]
    show ?thesis using B by blast
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_2_split_goal_3: "vc.linear_modular_inverse_entail_wit_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises P for p_pre vs i
  proof -
    have ib: "2 \<le> i \<and> i < p_pre" using P by linarith
    note B = prefix_bounds__recurrence[OF P(2) ib P(8)]
    show ?thesis using B by blast
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_2_split_goal_4: "vc.linear_modular_inverse_entail_wit_2_split_goal_4"
  apply (intro allI impI)
  subgoal premises P for p_pre vs i
  proof -
    have ib: "2 \<le> i \<and> i < p_pre" using P by linarith
    note B = prefix_bounds__recurrence[OF P(2) ib P(8)]
    show ?thesis using B by blast
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_2_split_goal_5: "vc.linear_modular_inverse_entail_wit_2_split_goal_5"
  apply (intro allI impI)
  subgoal premises P for p_pre vs i
  proof -
    have ib: "2 \<le> i \<and> i < p_pre" using P by linarith
    note B = prefix_bounds__recurrence[OF P(2) ib P(8)]
    show ?thesis using B by blast
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_2_split_goal_6: "vc.linear_modular_inverse_entail_wit_2_split_goal_6"
  apply (intro allI impI)
  subgoal premises P for p_pre vs i
  proof -
    have ib: "2 \<le> i \<and> i < p_pre" using P by linarith
    note B = prefix_bounds__recurrence[OF P(2) ib P(8)]
    show ?thesis using B by blast
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_3_split_goal_1: "vc.linear_modular_inverse_entail_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises P for p_pre vs i q r
  proof -
    have ib: "2 \<le> i \<and> i < p_pre" using P by linarith
    show ?thesis by (rule prefix_step__recurrence[OF P(1) ib P(6) P(7) P(14) P(15)])
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_3_split_goal_2: "vc.linear_modular_inverse_entail_wit_3_split_goal_2"
  apply (intro allI impI)
  subgoal premises P
    using P(14) by (simp add: Zlength_app)
  done

lemma proof_of_linear_modular_inverse_entail_wit_1 [linear_modular_inverse_goal_vc_proofs]: "vc.linear_modular_inverse_entail_wit_1"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for p a
  proof -
    have lookup: "Positional.Znth (0::int) [1::int] 0 = 1"
      by (rule Positional.Znth0_cons)
    have zero: "(1::int) - 1 = 0" by linarith
    have prefix: "ModularInversePrefix p 2 [1]"
      unfolding ModularInversePrefix_def
    proof (intro allI impI)
      fix j :: int
      assume jb: "1 \<le> j \<and> j < 2"
      have j: "j = 1" using jb by linarith
      have c: "\<exists>k::int. 1 * 1 + p * k = 1"
        by (rule exI[of _ 0]) simp
      have positive: "(0::int) < 1" by linarith
      have bound: "1 < p" using h(4) by linarith
      have inverse: "CanonicalModularInverse p 1 1"
        unfolding CanonicalModularInverse_def
        using positive bound c by blast
      have entry: "Positional.Znth (j - 1) [1::int] 0 = 1"
        using j zero lookup by metis
      show "CanonicalModularInverse p j (Znth (j - 1) [1] 0)"
        using inverse entry j by metis
    qed
    note single = rules.IntArray.seg_single[of a 1 1,
      unfolded ArrayLib_Operations_Internal.seg_def
        StoreIntAsElement_Internal.cell_def StoreIntAsElement_Internal.sizeA_def
        DerivedNamesSig.derivable1_def]
    show ?thesis
      using h prefix single
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        ArrayLib_Operations_Internal.seg_def StoreIntAsElement_Internal.cell_def StoreIntAsElement_Internal.sizeA_def
        Positional.Zlength_def
        CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
      by (auto intro!: exI[where x="[1]"])
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_2 [linear_modular_inverse_goal_vc_proofs]: "vc.linear_modular_inverse_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for p vs i
  proof -
    have S1: "Znth (zrem p i - 1) vs 0 < p"
      by (rule proof_of_linear_modular_inverse_entail_wit_2_split_goal_1[rule_format]; fact)
    have S2: "0 < Znth (zrem p i - 1) vs 0"
      by (rule proof_of_linear_modular_inverse_entail_wit_2_split_goal_2[rule_format]; fact)
    have S3: "p-zquot p i < p"
      by (rule proof_of_linear_modular_inverse_entail_wit_2_split_goal_3[rule_format]; fact)
    have S4: "0 < p-zquot p i"
      by (rule proof_of_linear_modular_inverse_entail_wit_2_split_goal_4[rule_format]; fact)
    have S5: "zrem p i < i"
      by (rule proof_of_linear_modular_inverse_entail_wit_2_split_goal_5[rule_format]; fact)
    have S6: "1 \<le> zrem p i"
      by (rule proof_of_linear_modular_inverse_entail_wit_2_split_goal_6[rule_format]; fact)
    show ?thesis using S1 S2 S3 S4 S5 S6
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_linear_modular_inverse_entail_wit_3 [linear_modular_inverse_goal_vc_proofs]: "vc.linear_modular_inverse_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for p vs i q r
  proof -
    have S1: "linear_modular_inverse_lib.ModularInversePrefix p (i+1) (vs @ [zrem ((p-zquot p i) * Znth (zrem p i-1) vs 0) p])"
      by (rule proof_of_linear_modular_inverse_entail_wit_3_split_goal_1[rule_format]; fact)
    have S2: "Zlength (vs @ [zrem ((p-zquot p i) * Znth (zrem p i-1) vs 0) p]) = (i+1)-1"
      by (rule proof_of_linear_modular_inverse_entail_wit_3_split_goal_2[rule_format]; fact)
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_linear_modular_inverse_return_wit_1 [linear_modular_inverse_goal_vc_proofs]: "vc.linear_modular_inverse_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for p a vs i
  proof -
    have ip: "i = p" using h(1,6) by linarith
    show ?thesis
      using h(8) ip
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (auto intro!: exI[where x=vs])
  qed
  done

end

end
