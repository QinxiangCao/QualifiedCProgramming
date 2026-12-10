theory P005_1891A_sorting_with_twos_proof_manual
  imports P005_1891A_sorting_with_twos_goal P005_1891A_sorting_with_twos_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P005_1891A_sorting_with_twos_goal.P005_1891A_sorting_with_twos_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_is_power_of_two_return_wit_1_split_goal_1: "vc.is_power_of_two_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have bd: "1 \<le> x \<and> x \<le> 20" using h by simp
    have iff: "qcp_land x (x - 1) = 0 \<longleftrightarrow> (\<exists>m::int. 0 \<le> m \<and> x = zpow 2 m)"
      by (rule land_pred_power_iff__power_classification[OF bd])
    show ?thesis using iff h unfolding NonPowerOfTwo_def by simp
  qed
  done

lemma proof_of_is_power_of_two_return_wit_2_split_goal_1: "vc.is_power_of_two_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have bd: "1 \<le> x \<and> x \<le> 20" using h by simp
    have iff: "qcp_land x (x - 1) = 0 \<longleftrightarrow> (\<exists>m::int. 0 \<le> m \<and> x = zpow 2 m)"
      by (rule land_pred_power_iff__power_classification[OF bd])
    show ?thesis using iff h unfolding PowerOfTwoPrefix_def by simp
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (simp add: SortingWithTwosPrefix_def)

(* The current split no longer repeats this range fact; preserve the old complete proof. *)
lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (input::(int list)) (n_pre::int).
      ((n_pre = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 20) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((0 <= (Znth i input 0)) & ((Znth i input 0) <= 1000)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000))))))"
  apply (intro allI impI)
  subgoal premises h for xs n j
  proof -
    have bd: "0 \<le> j \<and> j < Zlength xs" using h(1) h(5) by simp
    show ?thesis by (rule h(4)[rule_format, OF bd])
  qed
  done

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs n i
  proof -
    show ?thesis unfolding SortingWithTwosPrefix_def
    proof (intro allI impI)
      fix j assume bd: "1 \<le> j \<and> j < i + 1"
      show "Znth (j-1) xs 0 \<le> Znth j xs 0 \<or> PowerOfTwoPrefix j (Zlength xs)"
      proof (cases "j < i")
        case True
        have old: "1 \<le> j \<and> j < i" using bd True by simp
        have pref: "\<forall>k. 1 \<le> k \<and> k < i \<longrightarrow> Znth (k-1) xs 0 \<le> Znth k xs 0 \<or> PowerOfTwoPrefix k (Zlength xs)"
          using h(9) unfolding SortingWithTwosPrefix_def .
        show ?thesis by (rule pref[rule_format, OF old])
      next
        case False
        have "j = i" using bd False by linarith
        then show ?thesis using h(1) by simp
      qed
    qed
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs n i ret
  proof -
    have ip: "PowerOfTwoPrefix i (Zlength xs)"
      using h(3) h(5) h(6) unfolding PowerOfTwoPrefix_def by auto
    show ?thesis unfolding SortingWithTwosPrefix_def
    proof (intro allI impI)
      fix j assume bd: "1 \<le> j \<and> j < i + 1"
      show "Znth (j-1) xs 0 \<le> Znth j xs 0 \<or> PowerOfTwoPrefix j (Zlength xs)"
      proof (cases "j < i")
        case True
        have old: "1 \<le> j \<and> j < i" using bd True by simp
        have pref: "\<forall>k. 1 \<le> k \<and> k < i \<longrightarrow> Znth (k-1) xs 0 \<le> Znth k xs 0 \<or> PowerOfTwoPrefix k (Zlength xs)"
          using h(12) unfolding SortingWithTwosPrefix_def .
        show ?thesis by (rule pref[rule_format, OF old])
      next
        case False
        have "j = i" using bd False by linarith
        then show ?thesis using ip by simp
      qed
    qed
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i
  proof -
    have eq: "i = Zlength xs0" using h(1,2,7) by linarith
    have len: "1 \<le> Zlength xs0" using h(2,3) by simp
    have prefix: "SortingWithTwosPrefix xs0 (Zlength xs0)" using h(8) eq by simp
    have reachable: "\<exists>final. rtranclp OnePrefixDecrement xs0 final \<and> mono_nondec final"
      by (rule sorting_prefix_reachable_monotone__final_success[OF len prefix])
    show ?thesis using reachable by (simp add: Spec_def)
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i retval
  proof -
    have bounds: "1 \<le> i \<and> i < Zlength xs0" using h(5,6,10) by simp
    have unreachable: "\<not> (\<exists>final. rtranclp OnePrefixDecrement xs0 final \<and> mono_nondec final)"
      by (rule reachable_nonpower_descent_refutes_mono__final_failure[OF h(3) bounds h(4)])
    show ?thesis using unreachable by (simp add: Spec_def)
  qed
  done

lemma proof_of_is_power_of_two_return_wit_1 [P005_1891A_sorting_with_twos_goal_vc_proofs]: "vc.is_power_of_two_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have pure: "NonPowerOfTwo x"
      by (rule proof_of_is_power_of_two_return_wit_1_split_goal_1[rule_format, OF h])
    show ?thesis using pure
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_is_power_of_two_return_wit_2 [P005_1891A_sorting_with_twos_goal_vc_proofs]: "vc.is_power_of_two_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x
  proof -
    have pure: "PowerOfTwoPrefix x x"
      by (rule proof_of_is_power_of_two_return_wit_2_split_goal_1[rule_format, OF h])
    show ?thesis using pure
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_1 [P005_1891A_sorting_with_twos_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note pure = proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis using pure by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P005_1891A_sorting_with_twos_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note pure = proof_of_solver_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis using pure by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P005_1891A_sorting_with_twos_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note pure = proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF h]
    show ?thesis using pure by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P005_1891A_sorting_with_twos_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n i
  proof -
    have spec: "Spec xs0 1"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm), OF h])
    show ?thesis
      using spec unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_solver_return_wit_2 [P005_1891A_sorting_with_twos_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n i retval
  proof -
    have spec: "Spec xs0 0"
      by (rule proof_of_solver_return_wit_2_split_goal_1[rule_format (no_asm), OF h])
    show ?thesis
      using spec unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

end

end
