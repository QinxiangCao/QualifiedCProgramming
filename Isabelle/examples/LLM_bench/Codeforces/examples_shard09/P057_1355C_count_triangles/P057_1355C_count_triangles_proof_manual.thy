theory P057_1355C_count_triangles_proof_manual
  imports P057_1355C_count_triangles_goal P057_1355C_count_triangles_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P057_1355C_count_triangles_goal.P057_1355C_count_triangles_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_11_split_goal_1: "vc.solver_safety_wit_11_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: max_def min_def; linarith)

lemma proof_of_solver_safety_wit_11_split_goal_2: "vc.solver_safety_wit_11_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: max_def min_def; linarith)

lemma proof_of_solver_safety_wit_12_split_goal_1: "vc.solver_safety_wit_12_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: max_def min_def; linarith)

lemma proof_of_solver_safety_wit_12_split_goal_2: "vc.solver_safety_wit_12_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: max_def min_def; linarith)

lemma proof_of_solver_safety_wit_18_split_goal_1: "vc.solver_safety_wit_18_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for a b c d s t lo hi p z m
  proof -
    have pn: "0 \<le> p" using H by linarith
    have zn: "0 \<le> z - c + 1" using H by linarith
    have zd: "z \<le> d" using H(17) by simp
    have zb: "z - c + 1 \<le> 500000" using H zd by linarith
    have prod: "p * (z - c + 1) \<le> (500000::int) * 500000"
      by (rule mult_mono; use H pn zn zb in linarith)
    have sb: "s - (a + b) \<le> (1000000::int)" using H(2,3,4,5,6,8) by linarith
    have scaled: "(s - (a + b)) * 250000000000 \<le> (1000000::int) * 250000000000"
      by (rule mult_right_mono[OF sb]; simp)
    have tb: "t \<le> (250000000000000000::int)" using H(10) scaled by linarith
    have pb: "p * (z - c + 1) \<le> (250000000000::int)" using prod by simp
    have bound: "t + p * (z - c + 1) \<le> (9223372036854775807::int)"
      using tb pb by linarith
    show ?thesis using bound by simp
  qed
  done

lemma proof_of_solver_safety_wit_18_split_goal_2: "vc.solver_safety_wit_18_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for a b c d s t lo hi p z m
  proof -
    have pn: "0 \<le> p" using H by linarith
    have zn: "0 \<le> z - c + 1" using H by linarith
    have prod: "0 \<le> p * (z - c + 1)" by (rule mult_nonneg_nonneg[OF pn zn])
    have bound: "(-9223372036854775808::int) \<le> t + p * (z - c + 1)"
      using H(9) prod by linarith
    show ?thesis using bound by simp
  qed
  done

lemma proof_of_solver_safety_wit_19_split_goal_1: "vc.solver_safety_wit_19_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for a b c d s t lo hi p z m
  proof -
    have pn: "0 \<le> p" using H by linarith
    have zn: "0 \<le> z - c + 1" using H by linarith
    have zd: "z \<le> d" using H(17) by simp
    have zb: "z - c + 1 \<le> 500000" using H zd by linarith
    have prod: "p * (z - c + 1) \<le> (500000::int) * 500000"
      by (rule mult_mono; use H pn zn zb in linarith)
    have pb: "p * (z - c + 1) \<le> (250000000000::int)" using prod by simp
    have bound: "p * (z - c + 1) \<le> (9223372036854775807::int)"
      using pb by linarith
    show ?thesis using bound by simp
  qed
  done

lemma proof_of_solver_safety_wit_19_split_goal_2: "vc.solver_safety_wit_19_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for a b c d s t lo hi p z m
  proof -
    have pn: "0 \<le> p" using H by linarith
    have zn: "0 \<le> z - c + 1" using H by linarith
    have prod: "0 \<le> p * (z - c + 1)" by (rule mult_nonneg_nonneg[OF pn zn])
    have bound: "(-9223372036854775808::int) \<le> p * (z - c + 1)"
      using prod by linarith
    show ?thesis using bound by simp
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (intro allI impI; rule triangle_prefix_initial__prefix_initialization; assumption)

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_2_1_split_goal_2: "vc.solver_entail_wit_2_1_split_goal_2"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_2_2_split_goal_2: "vc.solver_entail_wit_2_2_split_goal_2"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_2_3_split_goal_1: "vc.solver_entail_wit_2_3_split_goal_1"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_2_3_split_goal_2: "vc.solver_entail_wit_2_3_split_goal_2"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_2_4_split_goal_1: "vc.solver_entail_wit_2_4_split_goal_1"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_2_4_split_goal_2: "vc.solver_entail_wit_2_4_split_goal_2"
  by (auto simp: min_def max_def)

lemma proof_of_solver_entail_wit_3_1_split_goal_1: "vc.solver_entail_wit_3_1_split_goal_1"
  by (auto simp: min_def)

lemma proof_of_solver_entail_wit_3_1_split_goal_2: "vc.solver_entail_wit_3_1_split_goal_2"
  by (auto simp: min_def max_def; linarith)

lemma proof_of_solver_entail_wit_3_2_split_goal_1: "vc.solver_entail_wit_3_2_split_goal_1"
  by (auto simp: min_def)

lemma proof_of_solver_entail_wit_3_2_split_goal_2: "vc.solver_entail_wit_3_2_split_goal_2"
  by (auto simp: min_def max_def; linarith)

lemma proof_of_solver_entail_wit_4_1_split_goal_1: "vc.solver_entail_wit_4_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for a b c d s acc xl xh p zh
  proof -
    have AB: "1 <= a \<and> a <= b" using h by simp
    have S: "a+b <= s \<and> s <= b+c" using h by simp
    have E: "TriangleContribution a b c d s = (xh-xl+1)*(zh-c+1)"
      using h(1,11,12,13,17)
      by (simp add: TriangleContribution_def; linarith)
    show ?thesis using triangle_prefix_step__prefix_transition[OF AB h(4) h(5) S h(18)]
      by (simp only: E)
  qed
  done

lemma proof_of_solver_entail_wit_4_1_split_goal_2: "vc.solver_entail_wit_4_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for a b c d s acc xl xh p zh
  proof -
    have X0: "0 <= xh-xl+1" using h(13) by linarith
    have X: "xh-xl+1 <= 500000" using h(14,16) by linarith
    have Z0: "0 <= zh-c+1" using h(1) by linarith
    have Z: "zh-c+1 <= 500000" using h(2,3,4,6,17) by (simp add: min_def split: if_splits; linarith)
    have M: "(xh-xl+1)*(zh-c+1) <= (500000::int)*500000"
      by (rule mult_mono[OF X Z]) (simp_all add: Z0)
    show ?thesis using M h(10) by (simp add: algebra_simps; linarith)
  qed
  done

lemma proof_of_solver_entail_wit_4_1_split_goal_3: "vc.solver_entail_wit_4_1_split_goal_3"
  apply (intro allI impI)
  subgoal premises h for a b c d s acc xl xh p zh
  proof -
    have X: "0 <= xh-xl+1" using h(13) by linarith
    have Z: "0 <= zh-c+1" using h(1) by linarith
    have "0 <= (xh-xl+1)*(zh-c+1)" by (rule mult_nonneg_nonneg[OF X Z])
    then show ?thesis using h(9) by linarith
  qed
  done

lemma proof_of_solver_entail_wit_4_2_split_goal_1: "vc.solver_entail_wit_4_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for a b c d s acc xl xh p zh
  proof -
    have AB: "1 <= a \<and> a <= b" using h by simp
    have S: "a+b <= s \<and> s <= b+c" using h by simp
    have Z: "min d (s-1)-c+1 <= 0" using h(1,17) by linarith
    have E: "TriangleContribution a b c d s = 0"
      by (simp add: TriangleContribution_def max_absorb1[OF Z])
    show ?thesis using triangle_prefix_step__prefix_transition[OF AB h(4) h(5) S h(18)]
      by (simp add: E)
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H
    by (rule triangle_prefix_complete__final_result[OF H(2) H(3) H(4) H(5) H(1) H(11)])
  done

lemma proof_of_solver_safety_wit_11 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_safety_wit_11"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_safety_wit_11_split_goal_1[rule_format, OF H]
      proof_of_solver_safety_wit_11_split_goal_2[rule_format, OF H]
    by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq)
  done

lemma proof_of_solver_safety_wit_12 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_safety_wit_12"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_safety_wit_12_split_goal_1[rule_format, OF H]
      proof_of_solver_safety_wit_12_split_goal_2[rule_format, OF H]
    by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq)
  done

lemma proof_of_solver_safety_wit_18 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_safety_wit_18"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_safety_wit_18_split_goal_1[rule_format, OF H]
      proof_of_solver_safety_wit_18_split_goal_2[rule_format, OF H]
    by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq)
  done

lemma proof_of_solver_safety_wit_19 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_safety_wit_19"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_safety_wit_19_split_goal_1[rule_format, OF H]
      proof_of_solver_safety_wit_19_split_goal_2[rule_format, OF H]
    by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq)
  done

lemma proof_of_solver_entail_wit_1 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c d
  proof -
    have prefix: "TrianglePrefix a b c d (a+b) 0"
      using proof_of_solver_entail_wit_1_split_goal_1[rule_format, OF H] .
    show ?thesis using prefix
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note h1 = proof_of_solver_entail_wit_2_1_split_goal_1[rule_format, OF H]
    note h2 = proof_of_solver_entail_wit_2_1_split_goal_2[rule_format, OF H]
    from h1 h2 show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note h1 = proof_of_solver_entail_wit_2_2_split_goal_1[rule_format, OF H]
    note h2 = proof_of_solver_entail_wit_2_2_split_goal_2[rule_format, OF H]
    from h1 h2 show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_3 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_2_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note h1 = proof_of_solver_entail_wit_2_3_split_goal_1[rule_format, OF H]
    note h2 = proof_of_solver_entail_wit_2_3_split_goal_2[rule_format, OF H]
    from h1 h2 show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_4 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_2_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note h1 = proof_of_solver_entail_wit_2_4_split_goal_1[rule_format, OF H]
    note h2 = proof_of_solver_entail_wit_2_4_split_goal_2[rule_format, OF H]
    from h1 h2 show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_3_1 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for A B C D s total lo hi
  proof -
    have Z: "D = min D (s - 1)"
      by (rule proof_of_solver_entail_wit_3_1_split_goal_1[rule_format, OF H])
    have W: "hi - lo + 1 \<le> 500000"
      by (rule proof_of_solver_entail_wit_3_1_split_goal_2[rule_format, OF H])
    show ?thesis using Z W
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_3_2 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for A B C D s total lo hi
  proof -
    have Z: "s - 1 = min D (s - 1)"
      by (rule proof_of_solver_entail_wit_3_2_split_goal_1[rule_format, OF H])
    have W: "hi - lo + 1 \<le> 500000"
      by (rule proof_of_solver_entail_wit_3_2_split_goal_2[rule_format, OF H])
    show ?thesis using Z W
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_4_1 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_4_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note P = proof_of_solver_entail_wit_4_1_split_goal_1[rule_format, OF h]
    note B = proof_of_solver_entail_wit_4_1_split_goal_2[rule_format, OF h]
    note N = proof_of_solver_entail_wit_4_1_split_goal_3[rule_format, OF h]
    show ?thesis using P B N
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_4_2 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_entail_wit_4_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note P = proof_of_solver_entail_wit_4_2_split_goal_1[rule_format, OF h]
    show ?thesis using P
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P057_1355C_count_triangles_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S = proof_of_solver_return_wit_1_split_goal_1[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)]
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
