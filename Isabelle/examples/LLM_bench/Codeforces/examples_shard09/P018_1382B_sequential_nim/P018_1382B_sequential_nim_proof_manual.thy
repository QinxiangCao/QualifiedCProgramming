theory P018_1382B_sequential_nim_proof_manual
  imports P018_1382B_sequential_nim_goal P018_1382B_sequential_nim_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P018_1382B_sequential_nim_goal.P018_1382B_sequential_nim_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by auto

lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (piles::(int list)) (n_pre::int).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 100000) \<longrightarrow>
      (\<forall> i_3::int. (((0 <= i_3) & (i_3 < n_pre)) \<longrightarrow> ((1 <= (Znth i_3 piles 0)) & ((Znth i_3 piles 0) <= 1000000000)))) \<longrightarrow>
      (n_pre = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000))))))"
  by auto

lemma proof_of_solver_entail_wit_3_1_split_goal_1: "vc.solver_entail_wit_3_1_split_goal_1"
  unfolding LeadingOnes_def
  by (intro allI impI; auto)

lemma proof_of_solver_entail_wit_3_2_split_goal_1: "vc.solver_entail_wit_3_2_split_goal_1"
  unfolding LeadingOnes_def
  by (intro allI impI; auto)

lemma proof_of_solver_entail_wit_1 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S1
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_3_1 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for piles n c
  proof -
    note s = proof_of_solver_entail_wit_3_1_split_goal_1[THEN spec[where x=piles], THEN spec[where x=n], THEN spec[where x=c]]
    have p: "LeadingOnes piles c" using s H by blast
    show ?thesis using p
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (simp only: mem_Collect_eq; blast)
  qed
  done

lemma proof_of_solver_entail_wit_3_2 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for piles n c
  proof -
    note s = proof_of_solver_entail_wit_3_2_split_goal_1[THEN spec[where x=piles], THEN spec[where x=n], THEN spec[where x=c]]
    have p: "LeadingOnes piles c" using s H by blast
    show ?thesis using p
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (simp only: mem_Collect_eq; blast)
  qed
  done

lemma proof_of_solver_return_wit_1 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for piles a n c
  proof -
    have lt: "c < Zlength piles" using h by linarith
    have parity: "even c = False"
      using odd_of_nonnegative_rem_nonzero__return_semantics h by blast
    have lose: "\<not> FirstWins piles"
    proof
      assume "FirstWins piles"
      then obtain k where k: "LeadingOnes piles k"
        "(k = Zlength piles \<and> even k = False) \<or>
         (k < Zlength piles \<and> even k = True)"
        unfolding FirstWins_def by blast
      have "k = c" using leading_ones_unique__return_semantics k(1) h by blast
      then show False using k(2) lt parity by simp
    qed
    have spec: "Spec piles 0" using lose unfolding Spec_def by simp
    have bridge: "SolverReturnBridge 0 0" unfolding SolverReturnBridge_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x=0])
      using spec bridge by blast
  qed
  done

lemma proof_of_solver_return_wit_2 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for piles a n c
  proof -
    have lt: "c < Zlength piles" using h by linarith
    have parity: "even c = True"
      using even_of_nonnegative_rem_zero__return_semantics h by blast
    have win: "FirstWins piles"
      unfolding FirstWins_def
      apply (rule exI[where x=c])
      using h lt parity by blast
    have spec: "Spec piles 1" using win unfolding Spec_def by simp
    have bridge: "SolverReturnBridge 1 1" unfolding SolverReturnBridge_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x=1])
      using spec bridge by blast
  qed
  done

lemma proof_of_solver_return_wit_3 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for piles a n c
  proof -
    have eq: "c = Zlength piles" using h by simp
    have nonneg: "0 \<le> n" using h by linarith
    have parity_n: "even n = True"
      using even_of_nonnegative_rem_not_one__return_semantics[OF nonneg] h by blast
    have parity: "even c = True" using parity_n h by simp
    have lose: "\<not> FirstWins piles"
    proof
      assume "FirstWins piles"
      then obtain k where k: "LeadingOnes piles k"
        "(k = Zlength piles \<and> even k = False) \<or>
         (k < Zlength piles \<and> even k = True)"
        unfolding FirstWins_def by blast
      have "k = c" using leading_ones_unique__return_semantics k(1) h by blast
      then show False using k(2) eq parity by simp
    qed
    have spec: "Spec piles 0" using lose unfolding Spec_def by simp
    have bridge: "SolverReturnBridge 0 0" unfolding SolverReturnBridge_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x=0])
      using spec bridge by blast
  qed
  done

lemma proof_of_solver_return_wit_4 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for piles a n c
  proof -
    have eq: "c = Zlength piles" using h by simp
    have nonneg: "0 \<le> n" using h by linarith
    have nonzero: "zrem n 2 \<noteq> 0" using h by simp
    have parity_n: "even n = False"
      by (rule odd_of_nonnegative_rem_nonzero__return_semantics[OF nonneg nonzero])
    have parity: "even c = False" using parity_n h by simp
    have win: "FirstWins piles"
      unfolding FirstWins_def
      apply (rule exI[where x=c])
      using h eq parity by blast
    have spec: "Spec piles 1" using win unfolding Spec_def by simp
    have bridge: "SolverReturnBridge 1 1" unfolding SolverReturnBridge_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x=1])
      using spec bridge by blast
  qed
  done

end

end
