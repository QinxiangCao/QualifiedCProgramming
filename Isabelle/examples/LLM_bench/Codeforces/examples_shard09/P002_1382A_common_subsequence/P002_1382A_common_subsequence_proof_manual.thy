theory P002_1382A_common_subsequence_proof_manual
  imports P002_1382A_common_subsequence_goal P002_1382A_common_subsequence_proof_auto "Strategy_string.string_strategy_proof"

  P002_1382A_common_subsequence_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P002_1382A_common_subsequence_goal.P002_1382A_common_subsequence_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma legacy_solver_entail_wit_1_split_goal_1__retired:
  "(\<forall> (right::(int list)) (left::(int list)) (n_pre::int) (m_pre::int).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 1000) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 1000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((1 <= (Znth i left 0)) & ((Znth i left 0) <= 1000)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((1 <= (Znth i_2 right 0)) & ((Znth i_2 right 0) <= 1000)))) \<longrightarrow>
      (n_pre = (Zlength left)) \<longrightarrow>
      (m_pre = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full &(''seen'') (1001::int))) |-- (  \<lceil>(\<forall> k_2::int. (((0 <= k_2) & (k_2 < m_pre)) \<longrightarrow> ((1 <= (Znth k_2 right 0)) & ((Znth k_2 right 0) <= 1000))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by auto

lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (right::(int list)) (left::(int list)) (n_pre::int) (m_pre::int).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 1000) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 1000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((1 <= (Znth i left 0)) & ((Znth i left 0) <= 1000)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < m_pre)) \<longrightarrow> ((1 <= (Znth i_2 right 0)) & ((Znth i_2 right 0) <= 1000)))) \<longrightarrow>
      (n_pre = (Zlength left)) \<longrightarrow>
      (m_pre = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full &(''seen'') (1001::int))) |-- (  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by auto

lemma proof_of_solver_entail_wit_1_split_goal_spatial: "vc.solver_entail_wit_1_split_goal_spatial"
  unfolding DerivedNamesSig.derivable1_def
  by (simp add: CNotation.c_layout_operations_Internal.sizeof_char)

lemma proof_of_solver_entail_wit_3_split_goal_1: "vc.solver_entail_wit_3_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for left right n m seen i
    using seen_step__common_migration[OF H(10) H(1) H(8) H(12) H(13) H(14) H(15)] by blast
  done

lemma proof_of_solver_entail_wit_3_split_goal_2: "vc.solver_entail_wit_3_split_goal_2"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for left right n m seen i
    using seen_step__common_migration[OF H(10) H(1) H(8) H(12) H(13) H(14) H(15)] by blast
  done

lemma proof_of_solver_entail_wit_3_split_goal_3: "vc.solver_entail_wit_3_split_goal_3"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for left right n m seen i
    using seen_step__common_migration[OF H(10) H(1) H(8) H(12) H(13) H(14) H(15)] by blast
  done

lemma proof_of_solver_entail_wit_3_split_goal_4: "vc.solver_entail_wit_3_split_goal_4"
  apply (intro allI impI)
  subgoal premises p
    using p(12) by (simp only: Zlength_replace_Znth)
  done

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  by simp

lemma proof_of_solver_entail_wit_4_split_goal_2: "vc.solver_entail_wit_4_split_goal_2"
  apply (intro allI)
  apply (intro impI)
  subgoal premises p for left right n m seen i
  proof -
    have eq: "i = n" using p(1,11) by linarith
    show ?thesis using p(15) by (simp only: eq)
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_3: "vc.solver_entail_wit_4_split_goal_3"
  apply (intro allI)
  apply (intro impI)
  subgoal premises p for left right n m seen i
  proof -
    have eq: "i = n" using p(1,11) by linarith
    show ?thesis using p(14) by (simp only: eq)
  qed
  done

lemma legacy_solver_entail_wit_4_split_goal_4__retired:
  "(\<forall> (right::(int list)) (left::(int list)) (n_pre::int) (m_pre::int) (k_9::int) (seen_l_2::(int list)) (i::int).
      ((i >= n_pre) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 1000) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 1000) \<longrightarrow>
      (n_pre = (Zlength left)) \<longrightarrow>
      (m_pre = (Zlength right)) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < n_pre)) \<longrightarrow> ((1 <= (Znth k_6 left 0)) & ((Znth k_6 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_7::int. (((0 <= k_7) & (k_7 < m_pre)) \<longrightarrow> ((1 <= (Znth k_7 right 0)) & ((Znth k_7 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      ((Zlength seen_l_2) = 1001) \<longrightarrow>
      (\<forall> v_3::int. (((0 <= v_3) & (v_3 < 1001)) \<longrightarrow> (((Znth v_3 seen_l_2 0) = 0) | ((Znth v_3 seen_l_2 0) = 1)))) \<longrightarrow>
      (\<forall> k_8::int. (((0 <= k_8) & (k_8 < i)) \<longrightarrow> ((Znth (Znth k_8 left 0) seen_l_2 0) = 1))) \<longrightarrow>
      (\<forall> v_4::int. ((((0 <= v_4) & (v_4 < 1001)) & ((Znth v_4 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_9::int. (((0 <= k_9) & (k_9 < i)) & ((Znth k_9 left 0) = v_4))))) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l_2 0) = 0) | ((Znth v seen_l_2 0) = 1))))))"
  by simp

lemma legacy_solver_entail_wit_4_split_goal_5__retired:
  "(\<forall> (right::(int list)) (left::(int list)) (n_pre::int) (m_pre::int) (k_9::int) (seen_l_2::(int list)) (i::int).
      ((i >= n_pre) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 1000) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 1000) \<longrightarrow>
      (n_pre = (Zlength left)) \<longrightarrow>
      (m_pre = (Zlength right)) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < n_pre)) \<longrightarrow> ((1 <= (Znth k_6 left 0)) & ((Znth k_6 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_7::int. (((0 <= k_7) & (k_7 < m_pre)) \<longrightarrow> ((1 <= (Znth k_7 right 0)) & ((Znth k_7 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      ((Zlength seen_l_2) = 1001) \<longrightarrow>
      (\<forall> v_3::int. (((0 <= v_3) & (v_3 < 1001)) \<longrightarrow> (((Znth v_3 seen_l_2 0) = 0) | ((Znth v_3 seen_l_2 0) = 1)))) \<longrightarrow>
      (\<forall> k_8::int. (((0 <= k_8) & (k_8 < i)) \<longrightarrow> ((Znth (Znth k_8 left 0) seen_l_2 0) = 1))) \<longrightarrow>
      (\<forall> v_4::int. ((((0 <= v_4) & (v_4 < 1001)) & ((Znth v_4 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_9::int. (((0 <= k_9) & (k_9 < i)) & ((Znth k_9 left 0) = v_4))))) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < m_pre)) \<longrightarrow> ((1 <= (Znth k_2 right 0)) & ((Znth k_2 right 0) <= 1000))))))"
  by simp

lemma legacy_solver_entail_wit_4_split_goal_6__retired:
  "(\<forall> (right::(int list)) (left::(int list)) (n_pre::int) (m_pre::int) (k_9::int) (seen_l_2::(int list)) (i::int).
      ((i >= n_pre) \<longrightarrow>
      (1 <= n_pre) \<longrightarrow>
      (n_pre <= 1000) \<longrightarrow>
      (1 <= m_pre) \<longrightarrow>
      (m_pre <= 1000) \<longrightarrow>
      (n_pre = (Zlength left)) \<longrightarrow>
      (m_pre = (Zlength right)) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < n_pre)) \<longrightarrow> ((1 <= (Znth k_6 left 0)) & ((Znth k_6 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_7::int. (((0 <= k_7) & (k_7 < m_pre)) \<longrightarrow> ((1 <= (Znth k_7 right 0)) & ((Znth k_7 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      ((Zlength seen_l_2) = 1001) \<longrightarrow>
      (\<forall> v_3::int. (((0 <= v_3) & (v_3 < 1001)) \<longrightarrow> (((Znth v_3 seen_l_2 0) = 0) | ((Znth v_3 seen_l_2 0) = 1)))) \<longrightarrow>
      (\<forall> k_8::int. (((0 <= k_8) & (k_8 < i)) \<longrightarrow> ((Znth (Znth k_8 left 0) seen_l_2 0) = 1))) \<longrightarrow>
      (\<forall> v_4::int. ((((0 <= v_4) & (v_4 < 1001)) & ((Znth v_4 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_9::int. (((0 <= k_9) & (k_9 < i)) & ((Znth k_9 left 0) = v_4))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000))))))"
  by simp

lemma proof_of_solver_entail_wit_1 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for left right n m
  proof -
    note C = proof_of_solver_entail_wit_1_split_goal_spatial[
      THEN spec, where x=left, THEN spec, where x=right, THEN spec, where x=n, THEN spec, where x=m,
      THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4),
      THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8)]
    show ?thesis using C H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
  qed
  done

lemma proof_of_solver_entail_wit_2 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for left right a_pre n_pre b_pre m_pre retval
  proof -
  have N: "0 \<le> n_pre" using H by linarith
  show ?thesis
  apply (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  apply (intro allI impI)
  apply (rule exI[where x="ArrayLibCore.repeat_Z (0::int) 1001"])
  using H N
  by (auto simp: ArrayLibCore.repeat_Z_def Znth_def Zlength_def
    CNotation.c_layout_operations_Internal.sizeof_char intro: rotate__common_subsequence[OF FunAssertion.SL.join_comm FunAssertion.SL.join_assoc, THEN subsetD])
  qed
  done

lemma proof_of_solver_entail_wit_3 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for left right n_pre m_pre seen_l_2 i
  proof -
    have len: "Zlength (replace_Znth (Znth i left 0) (1::int) seen_l_2) = 1001"
      using proof_of_solver_entail_wit_3_split_goal_4[rule_format (no_asm), OF p] .
    note invariants = seen_step__common_migration[OF p(10) p(1) p(8) p(12) p(13) p(14) p(15)]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using len invariants by auto
  qed
  done

lemma proof_of_solver_entail_wit_4 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p
  proof -
    note s1 = proof_of_solver_entail_wit_4_split_goal_1[rule_format (no_asm), OF p]
    note s2 = proof_of_solver_entail_wit_4_split_goal_2[rule_format (no_asm), OF p]
    note s3 = proof_of_solver_entail_wit_4_split_goal_3[rule_format (no_asm), OF p]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using s1 s2 s3 by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (intro allI impI)
  subgoal premises H for left right a n b m seen j
  proof -
    have J: "j = m" using H(1,11) by linarith
    have N: "\<not>(\<exists>c. CommonNonempty left right c)"
      apply (rule no_common_from_seen__common_subsequence[where seen=seen])
      using H(6,7,14,16) J by auto
    have S: "Spec left right None" unfolding Spec_def using N by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def
        DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using S by blast
  qed
  done

lemma proof_of_solver_return_wit_2 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (intro allI impI)
  subgoal premises H for left right a n b m seen j
  proof -
    have R: "1 \<le> Znth j right 0 \<and> Znth j right 0 \<le> 1000"
      using H(1,9,10) by blast
    have V: "0 \<le> Znth j right 0 \<and> Znth j right 0 < 1001" using R by linarith
    have One: "Znth (Znth j right 0) seen 0 = 1" using H(13,17) V by blast
    obtain i where I: "0 \<le> i" "i < n" "Znth i left 0 = Znth j right 0"
      using H(15) V One by blast
    have S: "Spec left right (Some [Znth j right 0])"
      apply (rule singleton_minimum__common_subsequence[where i=i and j=j])
      using I H(6,7,1,10) by auto
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def
        DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        DerivedNamesSig.sepcon_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (elim exE conjE)
      subgoal premises P for h h1 h2
      proof -
        have J: "FunAssertion.SL.join h2 h1 h"
          using P(1) by (rule FunAssertion.SL.join_comm)
        show ?thesis
          apply (rule disjI2)
          apply (rule exI[where x="Some [Znth j right 0]"])
          apply (intro conjI)
            apply (rule S)
           apply (rule refl)
          apply (rule exI[where x=h2])
          apply (rule exI[where x=h1])
          using J P(2,3) by blast
      qed
      done
  qed
  done

end

end
