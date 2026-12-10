theory selection_sort_proof_manual
  imports selection_sort_goal selection_sort_proof_auto

  selection_sort_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: selection_sort_goal.selection_sort_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_sortArray_entail_wit_1_split_goal_1: "vc.sortArray_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_sortArray_entail_wit_1_split_goal_2: "vc.sortArray_entail_wit_1_split_goal_2"
  unfolding Positional.sublist_def
  by simp

lemma proof_of_sortArray_entail_wit_1_split_goal_3: "vc.sortArray_entail_wit_1_split_goal_3"
  by simp

lemma proof_of_sortArray_entail_wit_2_split_goal_1: "vc.sortArray_entail_wit_2_split_goal_1"
  proof (intro allI impI)
  fix l :: "int list" and n :: int and a :: "int list" and i :: int
  assume LEN: "Zlength a = n" and IN: "i < n" and N: "1 \<le> n"
    and MAX: "n \<le> 50000" and LO: "0 \<le> i" and HI: "i \<le> n"
    and PERM: "(\<lambda>xs ys. mset xs = mset ys) l a"
    and INC: "ListLib.increasing (Positional.sublist 0 i a)"
    and CROSS: "\<forall>p q::int. (((0 \<le> p \<and> p < i) \<and> i \<le> q) \<and> q < n) \<longrightarrow> Znth p a 0 \<le> Znth q a 0"
  have B: "i < i + 1 \<and> i + 1 \<le> Zlength a" using LEN IN by linarith
  have ALL: "\<forall>k::int. i \<le> k \<and> k < i + 1 \<longrightarrow> Znth i a 0 \<le> Znth k a 0"
  proof (rule allI)
    fix k :: int
    show "i \<le> k \<and> k < i + 1 \<longrightarrow> Znth i a 0 \<le> Znth k a 0"
    proof (rule impI)
      assume RANGE: "i \<le> k \<and> k < i + 1"
      have EQ: "k = i" using RANGE by linarith
      show "Znth i a 0 \<le> Znth k a 0" unfolding EQ by simp
    qed
  qed
  show "selection_sort_lib.selection_minimum (Positional.sublist i (i + 1) a) (Znth i a 0)"
    by (rule iffD2[OF selection_sort_lib.selection_minimum_index[OF conjI[OF LO order_refl] B] ALL])
qed

lemma proof_of_sortArray_entail_wit_2_split_goal_2: "(\<forall> (l::(int list)) (numsSize_pre::int) (a_2::(int list)) (i_2::int).
      (((Zlength a_2) = numsSize_pre) \<longrightarrow>
      (i_2 < numsSize_pre) \<longrightarrow>
      (1 <= numsSize_pre) \<longrightarrow>
      (numsSize_pre <= 50000) \<longrightarrow>
      (0 <= i_2) \<longrightarrow>
      (i_2 <= numsSize_pre) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a_2) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list))) \<longrightarrow>
      (\<forall> p_2::int. (\<forall> q_2::int. (((((0 <= p_2) & (p_2 < i_2)) & (i_2 <= q_2)) & (q_2 < numsSize_pre)) \<longrightarrow> ((Znth p_2 a_2 0) <= (Znth q_2 a_2 0))))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i_2)) & (i_2 <= q)) & (q < numsSize_pre)) \<longrightarrow> ((Znth p a_2 0) <= (Znth q a_2 0)))))))"
  by blast

lemma proof_of_sortArray_entail_wit_3_1_split_goal_1: "vc.sortArray_entail_wit_3_1_split_goal_1"
  by (intro allI impI; rule swap_minimum__selection; (assumption | (simp_all add: replace_Znth_def replace_nth_def; linarith)))

lemma proof_of_sortArray_entail_wit_3_1_split_goal_2: "vc.sortArray_entail_wit_3_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n a i j
  proof -
    have LEN: "Zlength a = n"
      using H(1) by (simp add: replace_Znth_def replace_nth_def)
    have IJ: "i < j" using H(8) by linarith
    have J: "j < Zlength a" using H(3) LEN by simp
    have CROSS: "\<forall>p q. 0 \<le> p \<and> p < i \<and> i \<le> q \<and> q < Zlength a
      \<longrightarrow> Znth p a 0 \<le> Znth q a 0"
      using H(12) LEN by blast
    show ?thesis using swap_cross__selection[OF H(6) IJ J CROSS] LEN H(14) by blast
  qed
  done

lemma proof_of_sortArray_entail_wit_3_1_split_goal_3: "vc.sortArray_entail_wit_3_1_split_goal_3"
  by (intro allI impI; subst swap_prefix__selection; (assumption | linarith))

lemma proof_of_sortArray_entail_wit_3_1_split_goal_4: "vc.sortArray_entail_wit_3_1_split_goal_4"
  by (intro allI impI; subst swap_mset__selection; (assumption | (simp_all add: replace_Znth_def replace_nth_def; linarith)))

lemma proof_of_sortArray_entail_wit_3_2_split_goal_1: "vc.sortArray_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n a i j
  proof -
    have IJ: "i<j" using H(8) by linarith
    have JL: "j<Zlength a" using H(1,3) by linarith
    show ?thesis by (rule minimum_extend__selection[OF H(6) IJ JL H(2) H(13)])
  qed
  done

lemma proof_of_sortArray_entail_wit_4_split_goal_1: "vc.sortArray_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n a i j
  proof -
    have J: "j=n" using H by linarith
    show ?thesis using cross_extend__selection[of i n a] H J by auto
  qed
  done

lemma proof_of_sortArray_entail_wit_4_split_goal_2: "vc.sortArray_entail_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n a i j
    using prefix_extend__selection[of i a] H by auto
  done

lemma proof_of_sortArray_return_wit_1_split_goal_1: "vc.sortArray_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n a i
  proof -
    have EQ: "i = Zlength a" using H(1) H(2) H(6) by linarith
    have FULL: "Positional.sublist 0 i a = a"
      using EQ by (simp add: Positional.sublist_def Zlength_def)
    show "ListLib.increasing a" using H(8) FULL by simp
  qed
  done

lemma proof_of_sortArray_entail_wit_1 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
    using proof_of_sortArray_entail_wit_1_split_goal_1[THEN spec[where x=l], THEN spec[where x=n]]
    proof_of_sortArray_entail_wit_1_split_goal_2[THEN spec[where x=l], THEN spec[where x=n]]
    proof_of_sortArray_entail_wit_1_split_goal_3[THEN spec[where x=l], THEN spec[where x=n]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_sortArray_entail_wit_2 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i
    using proof_of_sortArray_entail_wit_2_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i]]
    proof_of_sortArray_entail_wit_2_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_sortArray_entail_wit_3_1 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i j
    using proof_of_sortArray_entail_wit_3_1_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]]
    proof_of_sortArray_entail_wit_3_1_split_goal_3[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]]
    proof_of_sortArray_entail_wit_3_1_split_goal_4[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]] H
    proof_of_sortArray_entail_wit_3_1_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_sortArray_entail_wit_3_2 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i j
    using proof_of_sortArray_entail_wit_3_2_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_sortArray_entail_wit_4 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i j
    using proof_of_sortArray_entail_wit_4_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]]
    proof_of_sortArray_entail_wit_4_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_sortArray_return_wit_1 [selection_sort_goal_vc_proofs]: "vc.sortArray_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i
    using proof_of_sortArray_return_wit_1_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
  done

end

end
