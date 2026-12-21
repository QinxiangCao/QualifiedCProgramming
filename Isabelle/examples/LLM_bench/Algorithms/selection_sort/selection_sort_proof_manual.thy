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

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_sortArray_entail_wit_2_split_goal_2: "vc.sortArray_entail_wit_2_split_goal_2"
  by blast
*)

lemma proof_of_sortArray_entail_wit_3_1_split_goal_1: "vc.sortArray_entail_wit_3_1_split_goal_1"
  by (intro allI impI; rule swap_minimum__selection; (assumption | (simp_all add: replace_Znth_def replace_nth_def; linarith)))

lemma proof_of_sortArray_entail_wit_3_1_split_goal_2: "vc.sortArray_entail_wit_3_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n a i j p q
  proof -
    let ?x = "replace_Znth i (Znth j a 0) a"
    let ?y = "replace_Znth j (Znth i a 0) ?x"
    have len: "Zlength a = n" using H(1) by (simp only: Zlength_replace_Znth)
    have lenx: "Zlength ?x = n" by (simp only: Zlength_replace_Znth len)
    have lb: "Znth p ?y 0 = Znth p a 0"
    proof -
      have P: "Znth p ?y 0 = Znth p ?x 0"
        by (rule Znth_replace_Znth_Diff; use H(3,6,8,14) lenx in linarith)
      show ?thesis unfolding P by (rule Znth_replace_Znth_Diff; use H(6,7,14) len in linarith)
    qed
    have cross: "Znth p a 0 \<le> Znth r a 0" if "i \<le> r" "r < n" for r
    proof -
      have B: "((0 \<le> p \<and> p < i) \<and> i \<le> r) \<and> r < n" using H(14) that by linarith
      show ?thesis by (rule H(12)[THEN spec, THEN spec, THEN mp, OF B])
    qed
    have ge: "0 \<le> q" "q < n" using H(6,14) by linarith+
    show ?thesis
    proof (cases "q = j")
      case True
      have R: "Znth j ?y 0 = Znth i a 0"
        by (rule Znth_replace_Znth_Same; use H(3,6,8) lenx in linarith)
      show ?thesis using lb True R cross[OF order_refl H(7)] by simp
    next
      case False
      have R: "Znth q ?y 0 = Znth q ?x 0"
        by (rule Znth_replace_Znth_Diff; use H(3,6,8) ge False lenx in linarith)
      show ?thesis
      proof (cases "q = i")
        case True
        have S: "Znth i ?x 0 = Znth j a 0"
          by (rule Znth_replace_Znth_Same; use H(6,7) len in linarith)
        have ij: "i \<le> j" using H(8) by linarith
        show ?thesis using lb R True S cross[OF ij H(3)] by simp
      next
        case False
        have S: "Znth q ?x 0 = Znth q a 0"
          by (rule Znth_replace_Znth_Diff; use H(6,7) len ge False in linarith)
        have iq: "i \<le> q" using H(14) by linarith
        show ?thesis using lb R S cross[OF iq ge(2)] by simp
      qed
    qed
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
    by (blast 6)
  done

lemma proof_of_sortArray_entail_wit_2 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3
  proof -
    note S0 = proof_of_sortArray_entail_wit_2_split_goal_1[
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
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_sortArray_entail_wit_3_1 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4
  proof -
    note S0 = proof_of_sortArray_entail_wit_3_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)]]
    note S1 = proof_of_sortArray_entail_wit_3_1_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)]]
    note S2 = proof_of_sortArray_entail_wit_3_1_split_goal_3[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)]]
    note S3 = proof_of_sortArray_entail_wit_3_1_split_goal_4[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)]]
    show ?thesis using S0 S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_sortArray_entail_wit_3_2 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i j
    using proof_of_sortArray_entail_wit_3_2_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (blast 6)
  done

lemma proof_of_sortArray_entail_wit_4 [selection_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i j
    using proof_of_sortArray_entail_wit_4_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]]
    proof_of_sortArray_entail_wit_4_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=j]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (blast 6)
  done

lemma proof_of_sortArray_return_wit_1 [selection_sort_goal_vc_proofs]: "vc.sortArray_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i
    using proof_of_sortArray_return_wit_1_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (blast 6)
  done

end

end


