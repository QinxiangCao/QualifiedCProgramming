theory P045_569A_music_proof_manual
  imports P045_569A_music_goal P045_569A_music_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P045_569A_music_goal.P045_569A_music_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  unfolding MusicLoopInvariant_def
  by (simp add: zpow_def)

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  proof (intro allI impI)
  fix t initial q current cnt :: int
  assume guard: "current < t" and q: "2 \<le> q" and qu: "q \<le> 10000"
    and ip: "1 \<le> initial" and it: "initial < t" and tu: "t \<le> 100000"
    and cp: "1 \<le> current" and cu: "current \<le> (t-1)*q"
    and cnt: "0 \<le> cnt" and cs: "cnt < current"
    and inv: "MusicLoopInvariant t initial q cnt current"
  have eq: "current = initial*zpow q cnt"
    and history: "\<And>i. 0 \<le> i \<and> i < cnt \<Longrightarrow> initial*zpow q i < t"
    using inv unfolding MusicLoopInvariant_def by blast+
  have step: "zpow q (cnt+1) = q*zpow q cnt"
    using cnt by (simp add: zpow_def nat_add_distrib power_Suc)
  have neweq: "current*q = initial*zpow q (cnt+1)"
    by (simp only: step eq; simp add: mult_ac)
  have hist: "initial*zpow q i < t" if "0 \<le> i \<and> i < cnt+1" for i
  proof (cases "i < cnt")
    case True
    show ?thesis by (rule history) (use that True in blast)
  next
    case False
    have "i = cnt" using False that by linarith
    then show ?thesis using guard eq by simp
  qed
  show "MusicLoopInvariant t initial q (cnt+1) (current*q)"
    unfolding MusicLoopInvariant_def using cnt neweq hist by auto
qed

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for t initial q current cnt
  proof -
    have a: "current \<le> t-1" using h(1) by linarith
    have b: "0 \<le> q" using h(2) by linarith
    show ?thesis by (rule mult_right_mono[OF a b])
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for t initial q current cnt
  proof -
    have bounds: "1 \<le> initial \<and> initial < t" using h(4,5) by simp
    show ?thesis
      by (rule P045_569A_music_lib.music_loop_invariant_implies_spec__final_result[OF h(2) bounds h(1) h(11)])
  qed
  done

lemma proof_of_solver_entail_wit_1 [P045_569A_music_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for t initial q
  proof -
    note S = proof_of_solver_entail_wit_1_split_goal_1
    note A = spec[OF S, of t]
    note B = spec[OF A, of initial]
    note C = spec[OF B, of q]
    have inv: "MusicLoopInvariant t initial q 0 initial" using C h by simp
    show ?thesis
      using inv unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_solver_entail_wit_2 [P045_569A_music_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for t initial q current cnt
  proof -
    note S = proof_of_solver_entail_wit_2_split_goal_1
    note A = spec[OF S, of t]
    note B = spec[OF A, of initial]
    note C = spec[OF B, of q]
    note D = spec[OF C, of current]
    note E = spec[OF D, of cnt]
    have inv: "MusicLoopInvariant t initial q (cnt+1) (current*q)" using E h by simp
    note T = proof_of_solver_entail_wit_2_split_goal_2
    note F = spec[OF T, of t]
    note G = spec[OF F, of initial]
    note H = spec[OF G, of q]
    note I = spec[OF H, of current]
    note J = spec[OF I, of cnt]
    have bound: "current*q \<le> (t-1)*q" using J h by simp
    show ?thesis
      using inv bound unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_solver_return_wit_1 [P045_569A_music_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for t initial q current cnt
  proof -
    have result: "P045_569A_music_lib.Spec t initial q cnt"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format, OF h])
    show ?thesis using result
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
