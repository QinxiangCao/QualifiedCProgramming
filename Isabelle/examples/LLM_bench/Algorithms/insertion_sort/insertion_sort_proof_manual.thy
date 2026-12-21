theory insertion_sort_proof_manual
  imports insertion_sort_goal insertion_sort_proof_auto

  insertion_sort_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: insertion_sort_goal.insertion_sort_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_sortArray_return_wit_1_split_goal_1: "vc.sortArray_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n xs ys l0 l3 i
  proof -
    have empty: "ys = []"
      by (rule exhausted_tail__insertion_sort[OF H(1)]) (use H in auto)
    show ?thesis using H empty by simp
  qed
  done

lemma proof_of_sortArray_return_wit_1_split_goal_2: "vc.sortArray_return_wit_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n xs ys l0 l3 i
  proof -
    have empty: "ys = []"
      by (rule exhausted_tail__insertion_sort[OF H(1)]) (use H in auto)
    show ?thesis using H empty by simp
  qed
  done

lemma proof_of_sortArray_entail_wit_1 [insertion_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l a n r
  proof -
    obtain x xs where L: "l = x # xs" using H by (cases l; auto simp: Zlength_def)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="[x]"])
      apply (rule exI[where x=xs])
      apply (rule exI[where x="[x]"])
      apply (rule exI[where x=l])
      using H L by (auto simp: Zlength_def sep_exchange__insertion_sort)
  qed
  done

lemma proof_of_sortArray_entail_wit_2 [insertion_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l a n r q tail p all i
  proof -
    have len: "length q = length p" using H(10) by (metis size_mset)
    obtain z zs where T: "tail = z # zs" using H len
      by (cases tail; auto simp: Zlength_def)
    have read: "Znth i all 0 = z"
      using H(5,7) len T by (simp add: Znth_def Zlength_def nth_append)
    have outside: "Znth i p z = z"
      using H(7) len by (simp add: Znth_def Zlength_def)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=q])
      apply (rule exI[where x=p])
      apply (rule exI[where x=p])
      apply (rule exI[where x="[]"])
      apply (rule exI[where x=zs])
      apply (rule exI[where x=all])
      using H T read outside len by (auto simp: sep_exchange__insertion_sort)
  qed
  done

lemma proof_of_sortArray_entail_wit_3 [insertion_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l nums_pre numsSize_pre returnSize_pre l1_2 l2_2 l0_2 l3_2 l4_2 l5_2 key i j
  proof -
    have nonempty: "l2_2 \<noteq> []" using H(2,15) by auto
    obtain prefix z where S: "l2_2 = prefix @ [z]"
      using nonempty by (cases l2_2 rule: rev_cases) auto
    have J: "j = int (length prefix)" using H(15) S by simp
    have Z: "Znth j l5_2 0 = z"
      using H(13) by (simp add: S J Znth_def nth_append append_assoc)
    have greater: "key < z" using H(1) Z by simp
    have E: "l0_2 = prefix @ (z # l3_2)" using H(12) S by simp
    have update: "replace_Znth (j+1) (Znth j l5_2 0) l5_2 =
      (prefix @ (Znth j l0_2 key # z # l3_2)) @ l4_2"
      using H(13) E
      by (simp add: S J Z Znth_def nth_append replace_Znth_def replace_nth_def
          list_update_append append_assoc nat_add_distrib)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=l1_2])
      apply (rule exI[where x=prefix])
      apply (rule exI[where x=l0_2])
      apply (rule exI[where x="z # l3_2"])
      apply (rule exI[where x=l4_2])
      apply (rule exI[where x="replace_Znth (j+1) (Znth j l5_2 0) l5_2"])
      using H(3-12,16-18) greater E update
      by (auto simp: J DerivedNamesSig.sepcon_def intro: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_sortArray_entail_wit_4_1 [insertion_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_4_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l nums n ret a c b d tail e key i j
  proof -
    obtain w0 w1 w2 where F:
      "replace_Znth (j+1) key e = w0 @ w2" "l = w1 @ w2"
      "i+1 = Zlength w1" "1 \<le> i+1" "i+1 \<le> n"
      "mset w1 = mset w0" "increasing w0"
      using exit_negative__insertion_sort[of j l a key tail n i b c d e] H by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=w1])
      apply (rule exI[where x=w2])
      apply (rule exI[where x=w0])
      apply (rule exI[where x="replace_Znth (j+1) key e"])
      using F H(2,3,5)
      unfolding DerivedNamesSig.sepcon_def
      by (auto intro: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_sortArray_entail_wit_4_2 [insertion_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_4_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l nums n ret a c b d tail e key i j
  proof -
    obtain w0 w1 w2 where F:
      "replace_Znth (j+1) key e = w0 @ w2" "l = w1 @ w2"
      "i+1 = Zlength w1" "1 \<le> i+1" "i+1 \<le> n"
      "mset w1 = mset w0" "increasing w0"
      using exit_nonnegative__insertion_sort[of j e key l a tail n i b c d] H by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=w1])
      apply (rule exI[where x=w2])
      apply (rule exI[where x=w0])
      apply (rule exI[where x="replace_Znth (j+1) key e"])
      using F H(3,4,6)
      unfolding DerivedNamesSig.sepcon_def
      by (auto intro: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_sortArray_return_wit_1 [insertion_sort_goal_vc_proofs]: "vc.sortArray_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n xs ys l0 l3 i
  proof -
    have sorted: "ListLib.increasing l3"
      by (rule proof_of_sortArray_return_wit_1_split_goal_1
        [rule_format, OF H])
    have perm: "mset l = mset l3"
      by (rule proof_of_sortArray_return_wit_1_split_goal_2
        [rule_format, OF H])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using sorted perm by simp
  qed
  done

end

end

